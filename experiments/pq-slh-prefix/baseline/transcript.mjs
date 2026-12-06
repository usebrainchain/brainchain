import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';

export const DIGEST_CONTEXT = Buffer.from('brainchain.slh-dsa-sha2-192s.local.v1');
const hash = (name, ...parts) => createHash(name).update(Buffer.concat(parts)).digest();
const integer = bytes => BigInt('0x' + Buffer.from(bytes).toString('hex'));
const hex = bytes => '0x' + Buffer.from(bytes).toString('hex');

export function address(layer, tree, kind, keypair = 0, first = 0, second = 0) {
  assert(Number.isInteger(layer) && layer >= 0 && layer <= 6);
  assert(typeof tree === 'bigint' && tree >= 0n && tree < 1n << 54n);
  assert(Number.isInteger(kind) && kind >= 0 && kind <= 4);
  for (const word of [keypair, first, second]) assert(Number.isSafeInteger(word) && word >= 0 && word < 2 ** 32);
  const output = Buffer.alloc(22);
  output[0] = layer; output.writeBigUInt64BE(tree, 1); output[9] = kind;
  output.writeUInt32BE(keypair, 10); output.writeUInt32BE(first, 14); output.writeUInt32BE(second, 18);
  return output;
}

export function chainLengths(message) {
  assert.equal(message.length, 24);
  const lengths = [...message].flatMap(byte => [byte >>> 4, byte & 15]);
  const checksum = lengths.reduce((sum, digit) => sum + 15 - digit, 0);
  return [...lengths, checksum >>> 8, (checksum >>> 4) & 15, checksum & 15];
}

export function transcript(key, signature, message, context) {
  for (const bytes of [key, signature, message, context]) assert(bytes instanceof Uint8Array);
  if (key.length !== 48 || signature.length !== 16224 || message.length > 8192 || context.length > 255) return { shapeValid: false, valid: false };
  const seed = key.subarray(0, 24), expectedRoot = key.subarray(24), r = signature.subarray(0, 24);
  const prefixF = Buffer.concat([seed, Buffer.alloc(40)]), prefixH = Buffer.concat([seed, Buffer.alloc(104)]);
  const f = (adrs, value) => hash('sha256', prefixF, adrs, value).subarray(0, 24);
  const h = (adrs, ...values) => hash('sha512', prefixH, adrs, ...values).subarray(0, 24);
  const framed = Buffer.concat([Buffer.from([0, context.length]), context, message]);
  const digest = hash('sha512', r, seed, hash('sha512', r, key, framed), Buffer.alloc(4)).subarray(0, 39);
  const initialTree = integer(digest.subarray(30, 37)) & ((1n << 54n) - 1n);
  const initialLeaf = Number(integer(digest.subarray(37, 39)) & 511n);
  const md = integer(digest.subarray(0, 30));
  const forsRoots = [];
  for (let i = 0; i < 17; i++) {
    let index = Number((md >> BigInt(240 - 14 * (i + 1))) & 16383n) + (i << 14);
    let offset = 24 + i * 360;
    let node = f(address(0, initialTree, 3, initialLeaf, 0, index), signature.subarray(offset, offset + 24));
    for (let height = 0; height < 14; height++) {
      offset += 24; const sibling = signature.subarray(offset, offset + 24);
      node = index & 1 ? h(address(0, initialTree, 3, initialLeaf, height + 1, index >>> 1), sibling, node)
        : h(address(0, initialTree, 3, initialLeaf, height + 1, index >>> 1), node, sibling);
      index >>>= 1;
    }
    forsRoots.push(node);
  }
  const forsRoot = h(address(0, initialTree, 4, initialLeaf), ...forsRoots);
  const roots = [];
  let root = forsRoot, tree = initialTree, leaf = initialLeaf, chainSteps = 0;
  for (let layer = 0; layer < 7; layer++) {
    const offset = 6144 + layer * 1440, lengths = chainLengths(root), endpoints = [];
    for (let chain = 0; chain < 51; chain++) {
      let value = signature.subarray(offset + chain * 24, offset + (chain + 1) * 24);
      for (let step = lengths[chain]; step < 15; step++) { value = f(address(layer, tree, 0, leaf, chain, step), value); chainSteps++; }
      endpoints.push(value);
    }
    root = h(address(layer, tree, 1, leaf), ...endpoints);
    let index = leaf;
    for (let height = 0; height < 9; height++) {
      const start = offset + 1224 + height * 24, sibling = signature.subarray(start, start + 24);
      root = index & 1 ? h(address(layer, tree, 2, 0, height + 1, index >>> 1), sibling, root)
        : h(address(layer, tree, 2, 0, height + 1, index >>> 1), root, sibling);
      index >>>= 1;
    }
    roots.push(hex(root)); leaf = Number(tree & 511n); tree >>= 9n;
  }
  return { shapeValid: true, valid: root.equals(expectedRoot), digest: hex(digest), tree: initialTree.toString(), leaf: initialLeaf, forsRoot: hex(forsRoot), roots, chainSteps };
}
