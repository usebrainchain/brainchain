import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { lstat, readFile, realpath, writeFile } from 'node:fs/promises';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { slh_dsa_sha2_192s as slh } from '@noble/post-quantum/slh-dsa.js';
import { DIGEST_CONTEXT, transcript } from './baseline/transcript.mjs';

const root = dirname(fileURLToPath(import.meta.url));
const sha256 = value => createHash('sha256').update(value).digest('hex');
const hex = value => '0x' + Buffer.from(value).toString('hex');

async function main() {
  const { values } = parseArgs({ options: { out: { type: 'string', default: join(root, 'intents.json') } } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists; choose --out NEW_FILE'); }
  catch (error) { if (error.code !== 'ENOENT') throw error; }
  assert(Number(process.versions.node.split('.')[0]) >= 24, 'Node 24 or newer required');
  const packageBytes = await readFile(join(root, 'node_modules/@noble/post-quantum/package.json'));
  assert.equal(JSON.parse(packageBytes).version, '0.7.1');
  const modulePath = await realpath(fileURLToPath(import.meta.resolve('@noble/post-quantum/slh-dsa.js')));
  assert(modulePath.startsWith(await realpath(join(root, 'node_modules')) + '/'));
  const moduleBytes = await readFile(modulePath);
  assert.equal(sha256(moduleBytes), '95c9292df4c2b371f6547d63ebe933d50c058f8068543285c665f4b54e14abe5');
  const sourceBytes = await readFile(fileURLToPath(import.meta.url));
  assert.deepEqual(slh.lengths, { publicKey: 48, secretKey: 96, signature: 16224, seed: 72, signRand: 24 });
  assert.equal(DIGEST_CONTEXT.toString(), 'brainchain.slh-dsa-sha2-192s.local.v1');
  const cases = [];
  for (let id = 1; id <= 32; ++id) {
    const seed = randomBytes(slh.lengths.seed), entropy = randomBytes(slh.lengths.signRand), payload = randomBytes(32);
    let secretKey;
    try {
      const keys = slh.keygen(seed);
      secretKey = keys.secretKey;
      const publicKey = Buffer.from(keys.publicKey);
      const signature = slh.sign(payload, secretKey, { context: DIGEST_CONTEXT, extraEntropy: entropy });
      assert.equal(signature.length, 16224);
      assert.equal(slh.verify(signature, payload, publicKey, { context: DIGEST_CONTEXT }), true);
      assert.equal(transcript(publicKey, signature, payload, DIGEST_CONTEXT).valid, true);
      cases.push({ id, publicKey: hex(publicKey), signature: hex(signature), payload: hex(payload), context: hex(DIGEST_CONTEXT), expected: true });
    } finally {
      secretKey?.fill(0);
      seed.fill(0);
      entropy.fill(0);
    }
    console.log(JSON.stringify({ generated: cases.length, total: 32 }));
  }
  assert.equal(new Set(cases.map(item => item.publicKey)).size, 32);
  assert.deepEqual(await readFile(fileURLToPath(import.meta.url)), sourceBytes);
  const fixture = {
    version: 'brainchain.local-slh-sha2-192s-intents.v1', recordedAt: new Date().toISOString(), suite: 'SLH-DSA-SHA2-192s',
    signatureInterface: 'external', preHash: 'pure', payloadBytes: 32, context: hex(DIGEST_CONTEXT),
    implementation: { package: '@noble/post-quantum', version: '0.7.1', packageSha256: sha256(packageBytes), moduleSha256: sha256(moduleBytes), preparationSha256: sha256(sourceBytes) },
    generation: '32 fresh random test keys, payloads and hedged signatures; retained fields contain public verification inputs only',
    limitations: ['These are generated local samples, not official NIST vectors or a worst-case gas bound.', 'Regeneration creates different fresh samples; signing keys, seeds and signing entropy are not persisted.', 'Explicit zeroing covers the caller-held secret buffers; it is not a process-wide memory-erasure guarantee.'],
    cases,
  };
  const bytes = JSON.stringify(fixture, null, 2) + '\n';
  await writeFile(output, bytes, { flag: 'wx', mode: 0o644 });
  console.log(JSON.stringify({ result: 'passed', cases: cases.length, bytes: Buffer.byteLength(bytes), sha256: sha256(bytes) }));
}
main().catch(error => { console.error(error.message.replaceAll(root, '$PQ_SLH_BUDGET')); process.exitCode = 1; });
