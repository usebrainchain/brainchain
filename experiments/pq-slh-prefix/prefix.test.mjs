import assert from 'node:assert/strict';
import test from 'node:test';
import { sha512 } from '@noble/hashes/sha2.js';
import { boundaryLengths, cache, digest, seeds, suffix } from './oracles.mjs';

test('raw prefix state retains all eight words before final padding', () => {
  assert.equal(cache(seeds[1]), '0x66070292b982506ed755c986816673f32f20c326445201dcc2222e093805ccfbb4ac7a95d918f3e0f00e6b9ba948dfcf1a18fd3d02c9d7febfb5c9fe137dcab1');
  assert.notEqual(cache(seeds[1]), digest(seeds[1], Buffer.alloc(0)));
});

test('independent full hashes match cloned continuation across padding boundaries', () => {
  for (const seed of seeds) {
    const state = sha512.create().update(Buffer.concat([seed, Buffer.alloc(104)]));
    const before = state.get();
    for (const length of boundaryLengths) assert.equal('0x' + Buffer.from(state.clone().update(suffix(length)).digest()).toString('hex'), digest(seed, suffix(length)));
    assert.deepEqual(state.get(), before); assert.equal(state.finished, false); assert.equal(state.length, 128);
  }
});

test('seed changes produce distinct raw states and digests', () => {
  for (const seed of seeds) {
    const changed = Buffer.from(seed); changed[23] ^= 1;
    assert.notEqual(cache(seed), cache(changed));
    assert.notEqual(digest(seed, suffix(112)), digest(changed, suffix(112)));
  }
});
