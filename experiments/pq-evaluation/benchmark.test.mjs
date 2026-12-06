import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import { ml_dsa65 } from '@noble/post-quantum/ml-dsa.js';
import { slh_dsa_sha2_192s, slh_dsa_shake_192s } from '@noble/post-quantum/slh-dsa.js';

const report = JSON.parse(await readFile(new URL('./reports/benchmark.json', import.meta.url), 'utf8'));
const algorithms = new Map([
  ['ML-DSA-65', [ml_dsa65, 1952, 3309]],
  ['SLH-DSA-SHA2-192s', [slh_dsa_sha2_192s, 48, 16224]],
  ['SLH-DSA-SHAKE-192s', [slh_dsa_shake_192s, 48, 16224]],
]);

test('recorded comparison binds the same payload and pinned harness to every measured suite', async () => {
  assert.equal(report.result, 'passed');
  assert.equal(report.implementation.version, '0.7.1');
  assert.equal(report.input.payloadBytes, 32);
  assert.equal(report.input.payloadHex, createHash('sha256').update(report.input.payloadText).digest('hex'));
  assert.equal(Buffer.from(report.input.contextHex, 'hex').toString('utf8'), report.input.contextText);
  assert.deepEqual(report.suites.map(value => value.suite), [...algorithms.keys()]);
  for (const [name, expected] of Object.entries(report.sourceSha256)) {
    assert(['benchmark.mjs', 'package.json', 'package-lock.json'].includes(name));
    assert.equal(createHash('sha256').update(await readFile(new URL(name, import.meta.url))).digest('hex'), expected, `${name} differs from measured source`);
  }
  assert.equal(Object.keys(report.sourceSha256).length, 3);
  for (const entry of report.suites) {
    for (const operation of ['keygen', 'sign', 'verify']) {
      const measurements = entry[operation].samplesMs;
      assert.equal(measurements.length, report.methodology.measuredRoundsPerSuite);
      assert(measurements.length >= 3);
      assert(measurements.every(value => Number.isFinite(value) && value > 0));
      assert.equal(Math.min(...measurements), entry[operation].minMs);
      assert.equal(Math.max(...measurements), entry[operation].maxMs);
      assert.equal(measurements.reduce((sum, value) => sum + value, 0) / measurements.length, entry[operation].meanMs);
      const sorted = [...measurements].sort((a, b) => a - b);
      const lower = sorted[Math.floor((sorted.length - 1) / 2)];
      const upper = sorted[Math.floor(sorted.length / 2)];
      assert.equal((lower + upper) / 2, entry[operation].medianMs);
    }
    for (const check of ['validSignatures', 'mutatedMessageRejected', 'mutatedSignatureRejected', 'wrongContextRejected']) {
      assert.equal(entry.checks[check], report.methodology.measuredRoundsPerSuite);
    }
    assert.equal(entry.checks.warmupChecksPassed, report.methodology.warmupRoundsPerSuite);
    assert(entry.checks.warmupChecksPassed >= 1);
    assert.deepEqual(Object.keys(entry.publicFixture).sort(), ['publicKeyHex', 'signatureHex']);
  }
});

for (const [name, [algorithm, publicKeyBytes, signatureBytes]] of algorithms) {
  test(`${name} recorded public bytes verify and reject altered messages, signatures and contexts`, () => {
    const entry = report.suites.find(value => value.suite === name);
    const publicKey = Buffer.from(entry.publicFixture.publicKeyHex, 'hex');
    const signature = Buffer.from(entry.publicFixture.signatureHex, 'hex');
    const message = Buffer.from(report.input.payloadHex, 'hex');
    const context = Buffer.from(report.input.contextHex, 'hex');
    assert.equal(publicKey.length, publicKeyBytes);
    assert.equal(signature.length, signatureBytes);
    assert.equal(entry.publicKeyBytes, publicKey.length);
    assert.equal(entry.signatureBytes, signature.length);
    assert.equal(entry.publicKeyAndSignatureBytes, publicKey.length + signature.length);
    assert.equal(algorithm.verify(signature, message, publicKey, { context }), true);
    for (const position of [0, Math.floor(signature.length / 2), signature.length - 1]) {
      const altered = Buffer.from(signature);
      altered[position] ^= 1;
      assert.equal(algorithm.verify(altered, message, publicKey, { context }), false);
    }
    for (const position of [0, message.length - 1]) {
      const altered = Buffer.from(message);
      altered[position] ^= 1;
      assert.equal(algorithm.verify(signature, altered, publicKey, { context }), false);
    }
    assert.equal(algorithm.verify(signature, message, publicKey, { context: new Uint8Array() }), false);
    assert.equal(algorithm.verify(signature, message, publicKey, { context: new TextEncoder().encode('BrainChain/PQ-evaluation/receipt/v1') }), false);
    assert.equal(algorithm.verify(signature.subarray(1), message, publicKey, { context }), false);
  });
}
