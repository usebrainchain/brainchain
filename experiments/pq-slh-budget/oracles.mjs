import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { sha512 } from '@noble/hashes/sha2.js';
import { AbiCoder, hexlify, keccak256 } from 'ethers';

export const boundaryLengths = [0, 1, 23, 24, 31, 32, 70, 110, 111, 112, 113, 127, 128, 129, 238, 239, 240, 241, 430, 1246, 8192];
export const seeds = [Buffer.alloc(24), Buffer.from('0102030405060708090a0b0c0d0e0f101112131415161718', 'hex'), Buffer.alloc(24, 0xff)];
export const suffix = length => Buffer.from(Array.from({ length }, (_, i) => (i * 17 + 3) % 251));
export const digest = (seed, input) => '0x' + createHash('sha512').update(Buffer.concat([seed, Buffer.alloc(104), input])).digest('hex');
const nobleDigest = (seed, input) => hexlify(sha512.create().update(Buffer.concat([seed, Buffer.alloc(104)])).update(input).digest());

export function cache(seed) {
  const state = sha512.create().update(Buffer.concat([seed, Buffer.alloc(104)]));
  assert.equal(state.length, 128); assert.equal(state.pos, 0); assert.equal(state.finished, false);
  const halves = state.get(); assert.equal(halves.length, 16);
  const bytes = Buffer.alloc(64); halves.forEach((value, i) => bytes.writeUInt32BE(value >>> 0, i * 4));
  return hexlify(bytes);
}

export function continuation(seed, input) {
  const changed = Buffer.from(seed); changed[23] ^= 1;
  const original = cache(seed), mutated = cache(changed), coder = AbiCoder.defaultAbiCoder();
  const words = hex => [hex.slice(0, 66), '0x' + hex.slice(66)];
  const sentinel = coder.encode(['bytes', 'uint256'], [hexlify(input), 0x123456789n]);
  for (const [prefix, suffix] of [[seed, input], [changed, input], [seed, Buffer.alloc(64)]]) assert.equal(nobleDigest(prefix, suffix), digest(prefix, suffix));
  return {
    cache: original, first: digest(seed, input), repeated: digest(seed, input), mutated: digest(changed, input), zeros: digest(seed, Buffer.alloc(64)),
    zeroHash: keccak256(Buffer.alloc(64)),
    live: keccak256(coder.encode(['bytes', 'bytes', 'bytes32[2]', 'bytes32[2]'], [hexlify(input), sentinel, words(original), words(mutated)])),
  };
}
