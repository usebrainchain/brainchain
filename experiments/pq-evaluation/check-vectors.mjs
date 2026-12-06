import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { constants } from 'node:fs';
import { access, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises';
import { delimiter, dirname, isAbsolute, join, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { slh_dsa_sha2_192s, slh_dsa_shake_192s } from '@noble/post-quantum/slh-dsa.js';

const directory = dirname(fileURLToPath(import.meta.url));
const revision = 'c719d09ba78c58c8a2083f0967c23fafb2e088bc';
const upstreamPath = 'gen-val/json-files/SLH-DSA-sigVer-FIPS205';
const sources = [
  { name: 'prompt.json', bytes: 30579590, sha256: '42c00dcb860901b310ab6b3b3e25c6cb18d473306cb6a173a8675e93c88245ad', gitBlobSha: '185b8cba519cabe418998124bc3b1f18dfb6e839' },
  { name: 'expectedResults.json', bytes: 39216, sha256: 'f7a5744806df55bd603fbefc637f438756246f963cd5160c5596ec3c7919d3fe', gitBlobSha: 'b076938898379fb81a2ffcd218f681ee6a9f5419' },
].map(source => ({ ...source, url: `https://raw.githubusercontent.com/usnistgov/ACVP-Server/${revision}/${upstreamPath}/${source.name}` }));
const suites = [
  { name: 'SLH-DSA-SHA2-192s', algorithm: slh_dsa_sha2_192s, group: 21, firstCase: 281, oidByte: '16' },
  { name: 'SLH-DSA-SHAKE-192s', algorithm: slh_dsa_shake_192s, group: 27, firstCase: 365, oidByte: '1c' },
];
const sha256 = value => createHash('sha256').update(value).digest('hex');

async function sourceHashes() {
  return Object.fromEntries(await Promise.all(['check-vectors.mjs', 'package.json', 'package-lock.json'].map(async name => [name, sha256(await readFile(join(directory, name)))])));
}

async function executable(command) {
  const paths = isAbsolute(command) || command.includes(sep)
    ? [resolve(command)]
    : (process.env.PATH ?? '').split(delimiter).filter(Boolean).map(path => join(path, command));
  for (const path of paths) {
    try {
      await access(path, constants.X_OK);
      return await realpath(path);
    } catch (error) {
      if (!['ENOENT', 'EACCES', 'ENOTDIR'].includes(error.code)) throw error;
    }
  }
  throw Object.assign(new Error('Native verifier unavailable'), { code: 'NATIVE_UNAVAILABLE' });
}

export function native(binary, args) {
  const result = spawnSync(binary, args, {
    encoding: 'utf8', timeout: 30000, maxBuffer: 1024 * 1024,
    env: { PATH: process.env.PATH ?? '', LC_ALL: 'C', OPENSSL_CONF: process.platform === 'win32' ? 'NUL' : '/dev/null' },
  });
  assert(!result.error && result.signal === null, 'Native invocation failed');
  return result;
}

export async function nativeInfo(command) {
  try {
    const binary = await executable(command);
    const version = native(binary, ['version']);
    assert.equal(version.status, 0);
    const measuredVersion = version.stdout.trim();
    assert(/^OpenSSL [0-9]+\.[0-9]+\.[0-9]+[a-z]? [A-Za-z0-9 .()+:-]+$/.test(measuredVersion));
    const algorithms = native(binary, ['list', '-signature-algorithms', '-provider', 'default']);
    assert.equal(algorithms.status, 0);
    for (const suite of suites) assert(algorithms.stdout.includes(suite.name));
    return { binary, evidence: { version: measuredVersion, binarySha256: sha256(await readFile(binary)), provider: 'default', configuration: 'OpenSSL configuration disabled for verification subprocesses' } };
  } catch {
    throw Object.assign(new Error('Native verifier unavailable'), { code: 'NATIVE_UNAVAILABLE' });
  }
}

async function readCorpus(cache, offline) {
  await mkdir(cache, { recursive: true });
  const documents = {};
  for (const source of sources) {
    const path = join(cache, source.name);
    let bytes;
    try {
      bytes = await readFile(path);
    } catch (error) {
      if (error.code !== 'ENOENT' || offline) throw error;
      const response = await fetch(source.url, { redirect: 'error', signal: AbortSignal.timeout(60000) });
      assert(response.ok, 'Pinned NIST source unavailable');
      bytes = Buffer.from(await response.arrayBuffer());
      assert.equal(bytes.length, source.bytes);
      assert.equal(sha256(bytes), source.sha256, 'Downloaded NIST source differs');
      await writeFile(path, bytes, { flag: 'wx', mode: 0o644 });
    }
    assert.equal(bytes.length, source.bytes);
    assert.equal(sha256(bytes), source.sha256, 'Cached NIST source differs');
    assert.equal(createHash('sha1').update(`blob ${bytes.length}\0`).update(bytes).digest('hex'), source.gitBlobSha);
    documents[source.name] = JSON.parse(bytes);
  }
  return documents;
}

function decode(value) {
  assert(typeof value === 'string' && /^(?:[a-fA-F0-9]{2})*$/.test(value), 'Invalid vector encoding');
  return Buffer.from(value, 'hex');
}

export async function checkVectors({ openssl = 'openssl', cache = join(directory, '.cache/nist-slh-dsa'), offline = false } = {}) {
  const nativeVerifier = await nativeInfo(openssl);
  const sourceSha256 = await sourceHashes();
  const moduleUrl = import.meta.resolve('@noble/post-quantum/slh-dsa.js');
  const packageInfo = JSON.parse(await readFile(new URL('./package.json', moduleUrl), 'utf8'));
  assert.equal(packageInfo.version, '0.7.1');
  const implementation = { package: '@noble/post-quantum', version: packageInfo.version, moduleSha256: sha256(await readFile(new URL(moduleUrl))) };
  const documents = await readCorpus(resolve(cache), offline);
  const prompt = documents['prompt.json'];
  const expected = documents['expectedResults.json'];
  for (const document of [prompt, expected]) {
    assert.equal(document.algorithm, 'SLH-DSA');
    assert.equal(document.mode, 'sigVer');
    assert.equal(document.revision, 'FIPS205');
  }
  assert.equal(prompt.vsId, expected.vsId);
  const groups = prompt.testGroups.filter(group => suites.some(suite => suite.name === group.parameterSet) && group.signatureInterface === 'external' && group.preHash === 'pure');
  assert.deepEqual(groups.map(group => group.tgId).sort((a, b) => a - b), [21, 27]);
  const cases = [];
  const temporary = await mkdtemp(join(resolve(cache), 'native-'));
  try {
    for (const suite of suites) {
      const group = groups.find(value => value.tgId === suite.group);
      assert.equal(group.parameterSet, suite.name);
      const expectedGroups = expected.testGroups.filter(value => value.tgId === suite.group);
      assert.equal(expectedGroups.length, 1);
      const expectedTests = expectedGroups[0].tests;
      const ids = Array.from({ length: 14 }, (_, index) => suite.firstCase + index);
      assert.deepEqual(group.tests.map(test => test.tcId), ids);
      assert.deepEqual(expectedTests.map(test => test.tcId), ids);
      assert.equal(expectedTests.filter(test => test.testPassed === true).length, 2);
      assert.equal(expectedTests.filter(test => test.testPassed === false).length, 12);
      for (let index = 0; index < group.tests.length; index++) {
        const test = group.tests[index];
        const wanted = expectedTests[index].testPassed;
        const publicKey = decode(test.pk);
        const signature = decode(test.signature);
        const message = decode(test.message);
        const context = decode(test.context);
        assert.equal(publicKey.length, 48);
        if (wanted) assert.equal(signature.length, 16224);
        assert(context.length <= 255);
        const js = suite.algorithm.verify(signature, message, publicKey, { context });
        const keyPath = join(temporary, 'public-key.der');
        const signaturePath = join(temporary, 'signature.bin');
        const messagePath = join(temporary, 'message.bin');
        // The FIPS 205 OIDs differ; both SPKI encodings carry a 48-byte public key.
        const spki = Buffer.concat([Buffer.from(`3040300b06096086480165030403${suite.oidByte}033100`, 'hex'), publicKey]);
        await writeFile(keyPath, spki);
        await writeFile(signaturePath, signature);
        await writeFile(messagePath, message);
        const verdict = native(nativeVerifier.binary, ['pkeyutl', '-verify', '-provider', 'default', '-pubin', '-keyform', 'DER', '-inkey', keyPath, '-rawin', '-in', messagePath, '-sigfile', signaturePath, '-pkeyopt', `hexcontext-string:${test.context}`]);
        const output = verdict.stdout + verdict.stderr;
        const accepted = verdict.status === 0 && output.includes('Signature Verified Successfully') && !output.includes('Signature Verification Failure');
        const rejected = verdict.status === 1 && output.includes('Signature Verification Failure') && !output.includes('Signature Verified Successfully');
        assert(accepted || rejected, 'Native verifier did not return a signature verdict');
        assert.equal(js, wanted, `JavaScript verdict differs at case ${test.tcId}`);
        assert.equal(accepted, wanted, `Native verdict differs at case ${test.tcId}`);
        cases.push({ suite: suite.name, tgId: group.tgId, tcId: test.tcId, expected: wanted, js, native: accepted, publicKeyBytes: publicKey.length, signatureBytes: signature.length, messageBytes: message.length, contextBytes: context.length });
      }
    }
  } finally {
    await rm(temporary, { recursive: true, force: true });
  }
  assert.equal(cases.length, 28);
  assert.equal(cases.filter(test => test.expected).length, 4);
  assert.equal(cases.filter(test => !test.expected).length, 24);
  assert.deepEqual(await sourceHashes(), sourceSha256, 'Runner source changed during verification');
  assert.equal(sha256(await readFile(nativeVerifier.binary)), nativeVerifier.evidence.binarySha256);
  assert.equal(sha256(await readFile(new URL(moduleUrl))), implementation.moduleSha256);
  return {
    version: 'brainchain.pq-vectors.v1', recordedAt: new Date().toISOString(), result: 'passed',
    scope: 'NIST external Pure SLH-DSA signature-verification sample vectors; no signing or key generation',
    input: { repository: 'https://github.com/usnistgov/ACVP-Server', revision, path: upstreamPath, files: sources, signatureInterface: 'external', preHash: 'pure', context: 'Exact vector context passed to both public Pure interfaces; OpenSSL default message encoding remains enabled' },
    implementation, native: nativeVerifier.evidence, runtime: { node: process.version }, sourceSha256,
    summary: suites.map(suite => {
      const selected = cases.filter(test => test.suite === suite.name);
      return { suite: suite.name, cases: selected.length, accepted: selected.filter(test => test.expected).length, rejected: selected.filter(test => !test.expected).length, jsMatches: selected.filter(test => test.js === test.expected).length, nativeMatches: selected.filter(test => test.native === test.expected).length };
    }),
    cases,
    limitations: [
      'These are 28 official sample signature-verification cases for two parameter sets, not full FIPS conformance, NIST validation, an audit or a security proof.',
      'Key generation, signing, internal/prehash interfaces, other parameter sets and onchain verification are not tested.',
      'OpenSSL is an independent native implementation; its measured executable hash and version do not reproduce or audit its shared libraries, compiler or operating system.',
      'No latency, gas, production throughput or quantum resistance of a blockchain is established. Only public test-vector inputs are used; no account keys or transactions are accessed.',
    ],
  };
}

async function main() {
  const { values } = parseArgs({ options: { openssl: { type: 'string', default: 'openssl' }, cache: { type: 'string' }, out: { type: 'string', default: join(directory, 'reports/vectors.json') }, offline: { type: 'boolean', default: false } } });
  const output = resolve(values.out);
  try {
    await access(output);
    throw Object.assign(new Error('Report already exists'), { code: 'REPORT_EXISTS' });
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
  const report = await checkVectors(values);
  await mkdir(dirname(output), { recursive: true });
  await writeFile(output, `${JSON.stringify(report, null, 2)}\n`, { flag: 'wx', mode: 0o644 });
  console.log(JSON.stringify({ result: report.result, summary: report.summary }));
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch(error => {
    if (error.code === 'NATIVE_UNAVAILABLE') console.error('Native verifier unavailable. Select OpenSSL with both SLH-DSA-192s algorithms using --openssl PATH; OpenSSL 3.5+ provides them in the default provider.');
    else if (['REPORT_EXISTS', 'EEXIST'].includes(error.code)) console.error('Output or cache file already exists; choose a fresh --out path. Nothing was overwritten.');
    else console.error('Vector verification failed. Check pinned dependencies, exact cached NIST inputs, native capability and output arguments. No successful report was written.');
    process.exitCode = 1;
  });
}
