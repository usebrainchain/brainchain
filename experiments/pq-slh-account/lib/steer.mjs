// Hostile, well-formed SLH-DSA-SHA2-192s signatures whose seven layers walk an exact number of WOTS+
// chain steps, for boundary tests of the capped verifier. Each layer message is a hash the signature
// controls through one authentication sibling (FORS tree 16 for layer 0, the top XMSS sibling of the
// layer below for layers 1 to 6). native/slh-steer.c searches that sibling for an exact step count;
// every result is recomputed here with the reference hash definitions before it is used.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { mkdir, readFile } from "node:fs/promises";
import { join } from "node:path";
import { address, chainLengths } from "../reference/transcript.mjs";
import { layerSteps } from "./slh-model.mjs";

const sha = (name, ...parts) => createHash(name).update(Buffer.concat(parts)).digest();
const integer = bytes => BigInt("0x" + Buffer.from(bytes).toString("hex"));
const hex = bytes => "0x" + Buffer.from(bytes).toString("hex");

/** A layer walks 45 + 15k steps with k = 17a + b, from the checksum's top two digits a and b. */
export function reachableLayerSteps(t) {
  if (!Number.isInteger(t) || t < 45 || t > 750 || (t - 45) % 15) return false;
  const k = (t - 45) / 15;
  return k !== 16 && k !== 33 && k <= 47;
}

/** The sibling the search returns: bytes 16..23 of the base replaced by a big-endian counter. */
export function siblingAt(base, counter) {
  const out = Buffer.from(base);
  out.writeBigUInt64BE(BigInt(counter), 16);
  return out;
}

/**
 * Compiles native/slh-steer.c once per source hash into cacheDir and returns a search function with
 * a result cache. A cached or fresh answer is only a counter; callers recompute the message.
 */
export async function nativeSearch({ root, cacheDir, clang = "/usr/bin/clang", opensslPrefix = "/opt/homebrew/opt/openssl@3", threads = 11, log = () => {} }) {
  const source = await readFile(join(root, "native/slh-steer.c"));
  const sourceSha256 = createHash("sha256").update(source).digest("hex");
  const libcrypto = join(opensslPrefix, "lib/libcrypto.a");
  const libcryptoSha256 = createHash("sha256").update(await readFile(libcrypto)).digest("hex");
  const binDir = join(cacheDir, "bin");
  await mkdir(binDir, { recursive: true });
  await mkdir(join(cacheDir, "results"), { recursive: true });
  const binary = join(binDir, `slh-steer-${sourceSha256.slice(0, 16)}-${libcryptoSha256.slice(0, 16)}`);
  const built = spawnSync(clang, ["-O3", "-Wall", "-Wextra", "-Werror", "-Wno-deprecated-declarations", `-I${join(opensslPrefix, "include")}`,
    "-o", binary, join(root, "native/slh-steer.c"), libcrypto], { encoding: "utf8" });
  assert.equal(built.status, 0, built.stderr);
  const clangVersion = spawnSync(clang, ["--version"], { encoding: "utf8" }).stdout.split("\n")[0];
  const provenance = { sourceSha256, libcryptoSha256, clang: clangVersion, threads };

  function search({ target, hprefix, adrs, node, sibling, nodeLeft, tprefix }) {
    const args = [hex(hprefix), hex(adrs), hex(node), hex(sibling), nodeLeft ? "1" : "0", ...(tprefix ? [hex(tprefix)] : [])];
    const key = createHash("sha256").update(JSON.stringify({ target, args })).digest("hex");
    const cached = join(cacheDir, "results", `${key}.json`);
    let answer;
    if (existsSync(cached)) {
      answer = JSON.parse(readFileSync(cached, "utf8"));
      log({ steer: "cached", target, counter: answer.counter });
    } else {
      log({ steer: "searching", target });
      const run = spawnSync(binary, [String(threads), String(target), ...args], { encoding: "utf8", maxBuffer: 1 << 20, stdio: ["ignore", "pipe", "inherit"] });
      assert.equal(run.status, 0, `slh-steer failed for target ${target}`);
      answer = JSON.parse(run.stdout);
      writeFileSync(cached, JSON.stringify(answer));
      log({ steer: "found", target, counter: answer.counter, attempts: answer.attempts, seconds: answer.seconds });
    }
    return { counter: answer.counter, attempts: answer.attempts ?? null, seconds: answer.seconds ?? null };
  }
  return { search, provenance };
}

/**
 * Builds a signature for (key, payload, context) whose layer i walks exactly targets[i] steps.
 * Every byte not steered comes from random(); the result is invalid unless the key was made for it.
 * base, if given, supplies every byte instead of random(); a layer whose steering sibling already
 * gives its target is kept, so a variant of a steered signature differs only where its targets do.
 */
export function steerSignature({ key, payload, context, targets, random, search, base }) {
  assert(key.length === 48 && payload.length === 32 && targets.length === 7);
  for (const t of targets) assert(reachableLayerSteps(t), `A layer cannot walk exactly ${t} steps`);
  const signature = base ? Buffer.from(base) : Buffer.from(random(16224));
  const seed = key.subarray(0, 24);
  const prefixF = Buffer.concat([seed, Buffer.alloc(40)]);
  const hprefix = Buffer.concat([seed, Buffer.alloc(104)]);
  const f = (adrs, value) => sha("sha256", prefixF, adrs, value).subarray(0, 24);
  const h = (adrs, ...values) => sha("sha512", hprefix, adrs, ...values).subarray(0, 24);
  const framed = Buffer.concat([Buffer.from([0, context.length]), context, payload]);
  const r = signature.subarray(0, 24);
  const digest = sha("sha512", r, seed, sha("sha512", r, key, framed), Buffer.alloc(4)).subarray(0, 39);
  const initialTree = integer(digest.subarray(30, 37)) & ((1n << 54n) - 1n);
  const initialLeaf = Number(integer(digest.subarray(37, 39)) & 511n);
  const md = integer(digest.subarray(0, 30));
  const searches = [];

  // FORS: trees 0..15 as signed; tree 16's top sibling steers the layer-0 message.
  const roots = [];
  let top;
  for (let i = 0; i < 17; i++) {
    let index = Number((md >> BigInt(240 - 14 * (i + 1))) & 16383n) + (i << 14);
    let offset = 24 + i * 360;
    let node = f(address(0, initialTree, 3, initialLeaf, 0, index), signature.subarray(offset, offset + 24));
    for (let height = 0; height < 14; height++) {
      offset += 24;
      if (i === 16 && height === 13) { top = { node, nodeLeft: (index & 1) === 0, offset, adrs: address(0, initialTree, 3, initialLeaf, 14, index >>> 1) }; break; }
      const sibling = signature.subarray(offset, offset + 24);
      node = index & 1 ? h(address(0, initialTree, 3, initialLeaf, height + 1, index >>> 1), sibling, node)
        : h(address(0, initialTree, 3, initialLeaf, height + 1, index >>> 1), node, sibling);
      index >>>= 1;
    }
    if (i < 16) roots.push(node);
  }
  const tprefix = Buffer.concat([hprefix, address(0, initialTree, 4, initialLeaf), ...roots]);
  const forsMessage = sibling => {
    const t = top.nodeLeft ? h(top.adrs, top.node, sibling) : h(top.adrs, sibling, top.node);
    return sha("sha512", tprefix, t).subarray(0, 24);
  };
  {
    const sibling = Buffer.from(signature.subarray(top.offset, top.offset + 24));
    const found = layerSteps(forsMessage(sibling)) === targets[0] && base ? { counter: sibling.readBigUInt64BE(16).toString(), kept: true }
      : search({ target: targets[0], hprefix, adrs: top.adrs, node: top.node, sibling, nodeLeft: top.nodeLeft, tprefix });
    const chosen = siblingAt(sibling, found.counter);
    assert.equal(layerSteps(forsMessage(chosen)), targets[0], "layer 0 search result does not reproduce");
    chosen.copy(signature, top.offset);
    searches.push({ layer: 0, ...found });
  }
  let message = forsMessage(signature.subarray(top.offset, top.offset + 24));

  const perLayer = [];
  let tree = initialTree, leaf = initialLeaf;
  for (let layer = 0; layer < 7; layer++) {
    const offset = 6144 + layer * 1440, lengths = chainLengths(message), endpoints = [];
    let steps = 0;
    for (let chain = 0; chain < 51; chain++) {
      let value = signature.subarray(offset + chain * 24, offset + (chain + 1) * 24);
      for (let step = lengths[chain]; step < 15; step++) { value = f(address(layer, tree, 0, leaf, chain, step), value); steps++; }
      endpoints.push(value);
    }
    perLayer.push(steps);
    let node = h(address(layer, tree, 1, leaf), ...endpoints);
    let index = leaf;
    for (let height = 0; height < 9; height++) {
      const start = offset + 1224 + height * 24;
      const adrs = address(layer, tree, 2, 0, height + 1, index >>> 1);
      if (height === 8 && layer < 6) {
        const sibling = Buffer.from(signature.subarray(start, start + 24));
        const nodeLeft = (index & 1) === 0;
        const current = nodeLeft ? h(adrs, node, sibling) : h(adrs, sibling, node);
        const found = layerSteps(current) === targets[layer + 1] && base ? { counter: sibling.readBigUInt64BE(16).toString(), kept: true }
          : search({ target: targets[layer + 1], hprefix, adrs, node, sibling, nodeLeft });
        const chosen = siblingAt(sibling, found.counter);
        const next = nodeLeft ? h(adrs, node, chosen) : h(adrs, chosen, node);
        assert.equal(layerSteps(next), targets[layer + 1], `layer ${layer + 1} search result does not reproduce`);
        chosen.copy(signature, start);
        searches.push({ layer: layer + 1, ...found });
      }
      const sibling = signature.subarray(start, start + 24);
      node = index & 1 ? h(adrs, sibling, node) : h(adrs, node, sibling);
      index >>>= 1;
    }
    message = node;
    leaf = Number(tree & 511n);
    tree >>= 9n;
  }
  assert.deepEqual(perLayer, targets);
  return { signature: new Uint8Array(signature), perLayer, totalSteps: perLayer.reduce((a, b) => a + b, 0), searches };
}
