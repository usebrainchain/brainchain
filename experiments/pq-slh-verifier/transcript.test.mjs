import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import { slh_dsa_sha2_192s } from '@noble/post-quantum/slh-dsa.js';
import { address, chainLengths, transcript } from './transcript.mjs';
const vectors = JSON.parse(await readFile(new URL('vectors.json', import.meta.url)));
const bytes = hex => Buffer.from(hex, 'hex');
test('all14 official Pure external vectors agree with an independent library', () => {
  assert.equal(vectors.cases.length, 14); let accepted = 0;
  for (const c of vectors.cases) {
    const output = transcript(bytes(c.pk), bytes(c.signature), bytes(c.message), bytes(c.context));
    assert.equal(output.valid, c.expected, `Transcript case${c.tcId}`);
    assert.equal(slh_dsa_sha2_192s.verify(bytes(c.signature), bytes(c.message), bytes(c.pk), { context: bytes(c.context) }), c.expected);
    if (output.shapeValid) assert(output.chainSteps >= 315 && output.chainSteps <= 5250);
    accepted += Number(output.valid);
  }
  assert.equal(accepted, 2);
});
test('ADRS fields are big-endian and type-specific cleared words remain zero', () => {
  assert.equal(address(6, 0x123456789abcdn, 3, 511, 14, 278527).toString('hex'), '06000123456789abcd03000001ff0000000e00043fff');
  assert.equal(address(1, 2n, 2, 0, 9, 0).subarray(10, 14).toString('hex'), '00000000');
  assert.equal(address(1, 2n, 1, 511).subarray(14).toString('hex'), '0000000000000000');
});
test('WOTS checksum imposes tight45..750 verification-step bounds', () => {
  const steps = message => chainLengths(message).reduce((sum, digit) => sum + 15 - digit, 0);
  assert.equal(steps(Buffer.alloc(24, 255)), 45);
  assert.equal(steps(Buffer.alloc(24)), 750);
  for (let c = 0; c <= 720; c++) {
    const total = c + 45 - ((c >>> 8) + ((c >>> 4) & 15) + (c & 15));
    assert(total >= 45 && total <= 750);
  }
});
