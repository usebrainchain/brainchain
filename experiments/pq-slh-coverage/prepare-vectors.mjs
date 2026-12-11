import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { lstat, mkdir, readFile, stat, writeFile } from 'node:fs/promises';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { slh_dsa_sha2_192s as slh } from '@noble/post-quantum/slh-dsa.js';

const root = fileURLToPath(new URL('./', import.meta.url));
const revision = 'c719d09ba78c58c8a2083f0967c23fafb2e088bc';
const suite = 'SLH-DSA-SHA2-192s';
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const sources = [
  { name: 'prompt.json', bytes: 5570836, sha256: 'b261941fdb250fa3f8613a1109b344d40fc96907afc327b0517780b387d4ed8a', gitBlobSha: '8509e4f99b526e57d3d86fcebf0ba45b2412ff64' },
  { name: 'expectedResults.json', bytes: 32595492, sha256: '4e0954ddcb751fd081ac46dcf96333cffb628ac6d1fcf1302804cd685b5cdeaf', gitBlobSha: '3858421eacd65b5c71d22c57f343aaf6b0adcdda' },
].map(source => ({ ...source, url: `https://raw.githubusercontent.com/usnistgov/ACVP-Server/${revision}/gen-val/json-files/SLH-DSA-sigGen-FIPS205/${source.name}` }));
const groups = [{ tgId: 21, deterministic: true, firstCase: 176, count: 7 }, { tgId: 57, deterministic: false, firstCase: 488, count: 7 }];

function decode(value, length) {
  assert(typeof value === 'string' && /^(?:[a-fA-F0-9]{2})*$/.test(value), 'Invalid corpus encoding');
  const bytes = Buffer.from(value, 'hex');
  if (length !== undefined) assert.equal(bytes.length, length, 'Unexpected corpus byte length');
  return bytes;
}

async function corpus(cache, offline) {
  const documents = [];
  for (const source of sources) {
    const path = join(cache, source.name);
    let bytes;
    try {
      assert.equal((await stat(path)).size, source.bytes, 'Cached corpus size differs');
      bytes = await readFile(path);
    } catch (error) {
      if (error.code !== 'ENOENT' || offline) throw error;
      const response = await fetch(source.url, { redirect: 'error', signal: AbortSignal.timeout(60000) });
      assert(response.ok && response.body, 'Pinned NIST source unavailable');
      const chunks = [];
      let size = 0;
      for await (const chunk of response.body) {
        size += chunk.length;
        assert(size <= source.bytes, 'Downloaded corpus is oversized');
        chunks.push(chunk);
      }
      bytes = Buffer.concat(chunks);
      assert.equal(bytes.length, source.bytes);
      assert.equal(hash(bytes), source.sha256, 'Downloaded corpus hash differs');
      await mkdir(cache, { recursive: true, mode: 0o700 });
      await writeFile(path, bytes, { flag: 'wx', mode: 0o600 });
    }
    assert.equal(bytes.length, source.bytes);
    assert.equal(hash(bytes), source.sha256, 'Corpus hash differs');
    assert.equal(createHash('sha1').update(`blob ${bytes.length}\0`).update(bytes).digest('hex'), source.gitBlobSha, 'Corpus Git blob differs');
    const document = JSON.parse(bytes);
    assert.equal(document.algorithm, 'SLH-DSA');
    assert.equal(document.mode, 'sigGen');
    assert.equal(document.revision, 'FIPS205');
    assert.equal(document.vsId, 53);
    assert.equal(document.isSample, true);
    documents.push(document);
  }
  return documents;
}

async function main() {
  const { values } = parseArgs({ options: {
    cache: { type: 'string', default: join(root, '.cache/nist-slh-siggen') },
    offline: { type: 'boolean', default: false },
    out: { type: 'string', default: join(root, 'vectors.json') },
  } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists; choose --out NEW_FILE'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  const [prompt, expected] = await corpus(resolve(values.cache), values.offline);
  const selected = prompt.testGroups.filter(group => group.parameterSet === suite && group.signatureInterface === 'external' && group.preHash === 'pure');
  assert.deepEqual(selected.map(group => group.tgId), groups.map(group => group.tgId));
  const cases = [];
  for (const selection of groups) {
    const inputs = selected.filter(group => group.tgId === selection.tgId);
    const answers = expected.testGroups.filter(group => group.tgId === selection.tgId);
    assert.equal(inputs.length, 1);
    assert.equal(answers.length, 1);
    const group = inputs[0], ids = Array.from({ length: selection.count }, (_, index) => selection.firstCase + index);
    assert.equal(group.testType, 'AFT');
    assert.equal(group.deterministic, selection.deterministic);
    assert.deepEqual(group.tests.map(test => test.tcId), ids);
    assert.deepEqual(answers[0].tests.map(test => test.tcId), ids);
    for (let index = 0; index < selection.count; index++) {
      const input = group.tests[index], answer = answers[0].tests[index];
      const secret = decode(input.sk, 96);
      try {
        const key = Buffer.from(secret.subarray(48));
        assert(key.equals(Buffer.from(slh.getPublicKey(secret))), 'Public-key extraction differs from Noble');
        const message = decode(input.message), context = decode(input.context), signature = decode(answer.signature, 16224);
        assert(message.length >= 1 && message.length <= 8192);
        assert(context.length <= 255);
        cases.push({ tgId: selection.tgId, tcId: input.tcId, deterministic: selection.deterministic,
          pk: key.toString('hex'), signature: signature.toString('hex'), message: message.toString('hex'), context: context.toString('hex'), expected: true });
      } finally { secret.fill(0); }
    }
  }
  assert.equal(cases.length, 14);
  const fixture = { version: 1, revision, suite, signatureInterface: 'external', preHash: 'pure', sources, groups, cases };
  await mkdir(dirname(output), { recursive: true });
  const encoded = JSON.stringify(fixture, null, 2) + '\n';
  await writeFile(output, encoded, { flag: 'wx', mode: 0o644 });
  console.log(JSON.stringify({ cases: cases.length, bytes: Buffer.byteLength(encoded), sha256: hash(encoded) }));
}

main().catch(error => { console.error(error.message.replaceAll(root, '$PQ_SLH_COVERAGE/')); process.exitCode = 1; });
