import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { lstat, readFile, writeFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
const revision = 'c719d09ba78c58c8a2083f0967c23fafb2e088bc';
const sources = [
  { name: 'prompt.json', bytes: 30579590, sha256: '42c00dcb860901b310ab6b3b3e25c6cb18d473306cb6a173a8675e93c88245ad' },
  { name: 'expectedResults.json', bytes: 39216, sha256: 'f7a5744806df55bd603fbefc637f438756246f963cd5160c5596ec3c7919d3fe' },
].map(item => ({ ...item, url: `https://raw.githubusercontent.com/usnistgov/ACVP-Server/${revision}/gen-val/json-files/SLH-DSA-sigVer-FIPS205/${item.name}` }));
const { values } = parseArgs({ options: { out: { type: 'string', default: fileURLToPath(new URL('vectors.json', import.meta.url)) } } });
try { await lstat(values.out); throw new Error('Output already exists'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
const documents = [];
for (const source of sources) {
  let bytes;
  try { bytes = await readFile(new URL(`../pq-evaluation/.cache/nist-slh-dsa/${source.name}`, import.meta.url)); }
  catch (error) {
    if (error.code !== 'ENOENT') throw error;
    const response = await fetch(source.url, { redirect: 'error', signal: AbortSignal.timeout(60000) });
    assert(response.ok); bytes = Buffer.from(await response.arrayBuffer());
  }
  assert.equal(bytes.length, source.bytes);
  assert.equal(createHash('sha256').update(bytes).digest('hex'), source.sha256);
  documents.push(JSON.parse(bytes));
}
const group = documents[0].testGroups.find(group => group.tgId === 21);
assert.equal(group.parameterSet, 'SLH-DSA-SHA2-192s'); assert.equal(group.signatureInterface, 'external'); assert.equal(group.preHash, 'pure');
assert.deepEqual(group.tests.map(test => test.tcId), Array.from({ length: 14 }, (_, i) => 281 + i));
const answers = documents[1].testGroups.find(group => group.tgId === 21).tests;
assert.deepEqual(answers.map(test => test.tcId), group.tests.map(test => test.tcId));
const cases = group.tests.map(test => ({ ...test, expected: answers.find(answer => answer.tcId === test.tcId).testPassed }));
assert.equal(cases.filter(test => test.expected).length, 2);
await writeFile(values.out, JSON.stringify({ version: 1, revision, sources, group: { tgId: 21, parameterSet: group.parameterSet, signatureInterface: 'external', preHash: 'pure' }, cases }, null, 2) + '\n', { flag: 'wx' });
