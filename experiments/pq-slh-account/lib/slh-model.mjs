// Cost model and hostile-input search for SLH-DSA-SHA2-192s verification of a 32-byte payload.
// The hash definitions mirror reference/transcript.mjs, whose address and chain-length helpers are reused.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { address, chainLengths } from "../reference/transcript.mjs";

export const PARAMETERS = Object.freeze({
  suite: "SLH-DSA-SHA2-192s", n: 24, h: 63, d: 7, hPrime: 9, a: 14, k: 17, lgw: 4, w: 16, m: 39, len1: 48, len2: 3, len: 51,
  publicKeyBytes: 48, signatureBytes: 16224, securityCategory: 3,
});

/** WOTS+ chain steps the verifier performs for one layer whose message is the given 24-byte value. */
export function layerSteps(message) {
  return chainLengths(message).reduce((sum, start) => sum + 15 - start, 0);
}

export function layerActiveChains(message) {
  return chainLengths(message).filter(start => start < 15).length;
}

/** Exact per-layer and seven-layer step distributions for uniformly random 24-byte layer messages. */
export function stepDistribution() {
  // S = sum of 48 values (15 - digit), each uniform on 0..15.
  let s = [1];
  for (let i = 0; i < PARAMETERS.len1; i++) {
    const next = new Array(s.length + 15).fill(0);
    for (let x = 0; x < s.length; x++) for (let v = 0; v < 16; v++) next[x + v] += s[x] / 16;
    s = next;
  }
  assert.equal(s.length, 721);
  const layer = new Array(751).fill(0);
  for (let checksum = 0; checksum <= 720; checksum++) {
    const extra = (15 - (checksum >> 8)) + (15 - ((checksum >> 4) & 15)) + (15 - (checksum & 15));
    layer[checksum + extra] += s[checksum];
  }
  let total = [1];
  for (let i = 0; i < PARAMETERS.d; i++) {
    const next = new Array(total.length + 750).fill(0);
    for (let x = 0; x < total.length; x++) if (total[x]) for (let y = 0; y < 751; y++) if (layer[y]) next[x + y] += total[x] * layer[y];
    total = next;
  }
  return { layer, total };
}

export function moments(p) {
  const mean = p.reduce((sum, q, x) => sum + q * x, 0);
  const variance = p.reduce((sum, q, x) => sum + q * (x - mean) ** 2, 0);
  return { mean, sd: Math.sqrt(variance) };
}

/** P(X > x) for a distribution array. */
export function tail(p, x) {
  let sum = 0;
  for (let i = p.length - 1; i > x; i--) sum += p[i];
  return sum;
}

/** Smallest value t with P(X >= t) <= probability. */
export function quantileAbove(p, probability) {
  let sum = 0;
  for (let t = p.length - 1; t >= 0; t--) {
    sum += p[t];
    if (sum > probability) return t + 1;
  }
  return 0;
}

const sha = (name, ...parts) => createHash(name).update(Buffer.concat(parts)).digest();
const integer = bytes => BigInt("0x" + Buffer.from(bytes).toString("hex"));

/**
 * Builds an invalid but well-formed signature for (key, payload, context) that maximizes (or
 * minimizes) the verifier's WOTS+ work. Each layer's message is the root computed from the previous
 * layer, so varying the top authentication sibling of layer i (or of the last FORS tree, for layer 0)
 * re-randomizes the next layer's message at the cost of one SHA-512 compression per attempt.
 */
export function searchSignature({ key, payload, context, attempts, objective, random }) {
  assert(key.length === 48 && payload.length === 32 && attempts >= 1);
  const better = objective === "max" ? (a, b) => a > b : (a, b) => a < b;
  const signature = Buffer.from(random(16224));
  const seed = key.subarray(0, 24);
  const prefixF = Buffer.concat([seed, Buffer.alloc(40)]);
  const prefixH = Buffer.concat([seed, Buffer.alloc(104)]);
  const hState = createHash("sha512").update(prefixH);
  const f = (adrs, value) => sha("sha256", prefixF, adrs, value).subarray(0, 24);
  const h = (adrs, ...values) => { const s = hState.copy(); s.update(adrs); for (const v of values) s.update(v); return s.digest().subarray(0, 24); };
  const framed = Buffer.concat([Buffer.from([0, context.length]), context, payload]);
  const r = signature.subarray(0, 24);
  const digest = sha("sha512", r, seed, sha("sha512", r, key, framed), Buffer.alloc(4)).subarray(0, 39);
  const initialTree = integer(digest.subarray(30, 37)) & ((1n << 54n) - 1n);
  const initialLeaf = Number(integer(digest.subarray(37, 39)) & 511n);
  const md = integer(digest.subarray(0, 30));
  const counter = (base, i) => { const out = Buffer.from(base); out.writeUInt32BE(i >>> 0, 20); return out; };

  // FORS roots; the last tree's top sibling is searched to steer the layer-0 message.
  const roots = [];
  let lastTop;
  for (let i = 0; i < 17; i++) {
    let index = Number((md >> BigInt(240 - 14 * (i + 1))) & 16383n) + (i << 14);
    let offset = 24 + i * 360;
    let node = f(address(0, initialTree, 3, initialLeaf, 0, index), signature.subarray(offset, offset + 24));
    for (let height = 0; height < 14; height++) {
      offset += 24;
      if (i === 16 && height === 13) { lastTop = { node, index, offset, adrs: address(0, initialTree, 3, initialLeaf, 14, index >>> 1) }; break; }
      const sibling = signature.subarray(offset, offset + 24);
      node = index & 1 ? h(address(0, initialTree, 3, initialLeaf, height + 1, index >>> 1), sibling, node)
        : h(address(0, initialTree, 3, initialLeaf, height + 1, index >>> 1), node, sibling);
      index >>>= 1;
    }
    if (i < 16) roots.push(node);
  }
  const tState = hState.copy().update(address(0, initialTree, 4, initialLeaf));
  for (const root of roots) tState.update(root);
  const forsCandidate = sibling => {
    const top = lastTop.index & 1 ? h(lastTop.adrs, sibling, lastTop.node) : h(lastTop.adrs, lastTop.node, sibling);
    return tState.copy().update(top).digest().subarray(0, 24);
  };
  const base0 = Buffer.from(signature.subarray(lastTop.offset, lastTop.offset + 24));
  let best = { score: layerSteps(forsCandidate(base0)), sibling: base0 };
  for (let i = 1; i < attempts; i++) {
    const sibling = counter(base0, i);
    const score = layerSteps(forsCandidate(sibling));
    if (better(score, best.score)) best = { score, sibling };
  }
  best.sibling.copy(signature, lastTop.offset);
  let message = forsCandidate(best.sibling);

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
        const left = index & 1;
        const at = (sibling) => left ? h(adrs, sibling, node) : h(adrs, node, sibling);
        const baseSibling = Buffer.from(signature.subarray(start, start + 24));
        let choice = { score: layerSteps(at(baseSibling)), sibling: baseSibling };
        for (let i = 1; i < attempts; i++) {
          const sibling = counter(baseSibling, i);
          const score = layerSteps(at(sibling));
          if (better(score, choice.score)) choice = { score, sibling };
        }
        choice.sibling.copy(signature, start);
      }
      const sibling = signature.subarray(start, start + 24);
      node = index & 1 ? h(adrs, sibling, node) : h(adrs, node, sibling);
      index >>>= 1;
    }
    message = node;
    leaf = Number(tree & 511n);
    tree >>= 9n;
  }
  return { signature: new Uint8Array(signature), perLayer, totalSteps: perLayer.reduce((a, b) => a + b, 0) };
}

/** Least squares for y = X·beta with a small dense normal-equation solve. */
export function leastSquares(rows, ys) {
  const k = rows[0].length;
  const a = Array.from({ length: k }, () => new Array(k + 1).fill(0));
  rows.forEach((row, n) => {
    for (let i = 0; i < k; i++) {
      for (let j = 0; j < k; j++) a[i][j] += row[i] * row[j];
      a[i][k] += row[i] * ys[n];
    }
  });
  for (let c = 0; c < k; c++) {
    let pivot = c;
    for (let r = c + 1; r < k; r++) if (Math.abs(a[r][c]) > Math.abs(a[pivot][c])) pivot = r;
    [a[c], a[pivot]] = [a[pivot], a[c]];
    for (let r = 0; r < k; r++) {
      if (r === c) continue;
      const factor = a[r][c] / a[c][c];
      for (let j = c; j <= k; j++) a[r][j] -= factor * a[c][j];
    }
  }
  const beta = a.map((row, i) => row[k] / row[i]);
  const residuals = rows.map((row, n) => ys[n] - row.reduce((sum, x, i) => sum + x * beta[i], 0));
  return { beta, residuals };
}
