import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { access, chmod, mkdir, mkdtemp, readFile, rm, stat, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { slh_dsa_sha2_192s, slh_dsa_shake_192s } from '@noble/post-quantum/slh-dsa.js';
import { native, nativeInfo } from './check-vectors.mjs';

const directory = dirname(fileURLToPath(import.meta.url));
const revision = 'c719d09ba78c58c8a2083f0967c23fafb2e088bc';
const sha256 = value => createHash('sha256').update(value).digest('hex');
const sources = [
  ['keyGen', 'prompt.json', 32454, '20a6614abc77fb6e9a6046727e07eddcd1d49bfad6d9b2cd6b8f01b5e05c2dc6', '61c63ac44f5bc016b7ee72d30ab99df5fce71d53'],
  ['keyGen', 'expectedResults.json', 45192, 'd3f5ba0b5e729b1dfe7907ef8fd600b6318e98c2879baec73dbad8c1e55ad092', 'cdf0e928821ded5f7886abb00874a12318f63da2'],
  ['sigGen', 'prompt.json', 5570836, 'b261941fdb250fa3f8613a1109b344d40fc96907afc327b0517780b387d4ed8a', '8509e4f99b526e57d3d86fcebf0ba45b2412ff64'],
  ['sigGen', 'expectedResults.json', 32595492, '4e0954ddcb751fd081ac46dcf96333cffb628ac6d1fcf1302804cd685b5cdeaf', '3858421eacd65b5c71d22c57f343aaf6b0adcdda'],
].map(([mode, name, bytes, hash, gitBlobSha]) => ({ mode, name, bytes, sha256: hash, gitBlobSha, url: `https://raw.githubusercontent.com/usnistgov/ACVP-Server/${revision}/gen-val/json-files/SLH-DSA-${mode}-FIPS205/${name}` }));
const suites = [
  { name: 'SLH-DSA-SHA2-192s', algorithm: slh_dsa_sha2_192s, oidByte: '16', keygenGroup: 5, firstKeygenCase: 41, signingGroups: [[21, 176, true], [57, 488, false]] },
  { name: 'SLH-DSA-SHAKE-192s', algorithm: slh_dsa_shake_192s, oidByte: '1c', keygenGroup: 6, firstKeygenCase: 51, signingGroups: [[27, 233, true], [63, 545, false]] },
];

async function sourceHashes() {
  const hashes = {};
  for (const name of ['check-keygen-signing.mjs', 'check-vectors.mjs', 'package.json', 'package-lock.json']) hashes[name] = sha256(await readFile(join(directory, name)));
  return hashes;
}

async function corpus(cache, offline) {
  const documents = {};
  for (const source of sources) {
    const path = join(cache, source.mode, source.name);
    let bytes;
    try {
      assert.equal((await stat(path)).size, source.bytes, 'Cached corpus size differs');
      bytes = await readFile(path);
    } catch (error) {
      if (error.code !== 'ENOENT' || offline) throw error;
      const response = await fetch(source.url, { redirect: 'error', signal: AbortSignal.timeout(60000) });
      assert(response.ok && response.body, 'Pinned NIST source unavailable');
      const chunks = [];
      let length = 0;
      for await (const chunk of response.body) {
        length += chunk.length;
        assert(length <= source.bytes, 'Downloaded corpus is oversized');
        chunks.push(chunk);
      }
      bytes = Buffer.concat(chunks);
      assert.equal(bytes.length, source.bytes);
      assert.equal(sha256(bytes), source.sha256, 'Downloaded corpus hash differs');
      await mkdir(dirname(path), { recursive: true, mode: 0o700 });
      await writeFile(path, bytes, { flag: 'wx', mode: 0o600 });
    }
    assert.equal(bytes.length, source.bytes);
    assert.equal(sha256(bytes), source.sha256, 'NIST corpus hash differs');
    assert.equal(createHash('sha1').update(`blob ${bytes.length}\0`).update(bytes).digest('hex'), source.gitBlobSha);
    const document = JSON.parse(bytes);
    assert.equal(document.algorithm, 'SLH-DSA');
    assert.equal(document.mode, source.mode);
    assert.equal(document.revision, 'FIPS205');
    assert.equal(document.vsId, 53);
    assert.equal(document.isSample, true);
    documents[`${source.mode}/${source.name}`] = document;
  }
  return documents;
}

function decode(hex, bytes) {
  assert(typeof hex === 'string' && /^(?:[a-fA-F0-9]{2})*$/.test(hex), 'Invalid vector bytes');
  if (bytes !== undefined) assert.equal(hex.length, bytes * 2, 'Unexpected vector length');
  return Buffer.from(hex, 'hex');
}

function group(document, id, first, count) {
  const groups = document.testGroups.filter(value => value.tgId === id);
  assert.equal(groups.length, 1);
  assert.deepEqual(groups[0].tests.map(value => value.tcId), Array.from({ length: count }, (_, index) => first + index));
  return groups[0];
}

function nativeSuccess(binary, args) {
  assert.equal(native(binary, args).status, 0, 'Native key generation or signing failed');
}

async function keygenCase(binary, paths, suite, input, expected) {
  const seed = decode(input.skSeed + input.skPrf + input.pkSeed, 72);
  for (const name of ['skSeed', 'skPrf', 'pkSeed']) assert.equal(input[name].length, 48);
  const expectedPublic = decode(expected.pk, 48);
  const expectedPrivate = decode(expected.sk, 96);
  let keys, nativePrivate;
  try {
    keys = suite.algorithm.keygen(seed);
    assert(Buffer.from(keys.publicKey).equals(expectedPublic), 'Noble public key differs');
    assert(Buffer.from(keys.secretKey).equals(expectedPrivate), 'Noble private key differs');
    nativeSuccess(binary, ['genpkey', '-provider', 'default', '-algorithm', suite.name, '-pkeyopt', `hexseed:${seed.toString('hex')}`, '-outform', 'DER', '-out', paths.private]);
    nativeSuccess(binary, ['pkey', '-provider', 'default', '-inform', 'DER', '-in', paths.private, '-pubout', '-outform', 'DER', '-out', paths.public]);
    nativePrivate = await readFile(paths.private);
    const privatePrefix = Buffer.from(`3072020100300b06096086480165030403${suite.oidByte}0460`, 'hex');
    assert.equal(nativePrivate.length, privatePrefix.length + 96);
    assert(nativePrivate.subarray(0, privatePrefix.length).equals(privatePrefix), 'Native private-key framing differs');
    assert(nativePrivate.subarray(privatePrefix.length).equals(expectedPrivate), 'Native private key differs');
    const nativePublic = await readFile(paths.public);
    const publicPrefix = Buffer.from(`3040300b06096086480165030403${suite.oidByte}033100`, 'hex');
    assert.equal(nativePublic.length, publicPrefix.length + 48);
    assert(nativePublic.subarray(0, publicPrefix.length).equals(publicPrefix), 'Native public-key framing differs');
    assert(nativePublic.subarray(publicPrefix.length).equals(expectedPublic), 'Native public key differs');
    return { suite: suite.name, tgId: suite.keygenGroup, tcId: input.tcId, seedBytes: 72, publicKeyBytes: 48, privateKeyBytes: 96, noblePublicKeyMatches: true, noblePrivateKeyMatches: true, nativePublicKeyMatches: true, nativePrivateKeyMatches: true, publicKeySha256: sha256(expectedPublic) };
  } finally {
    seed.fill(0);
    expectedPrivate.fill(0);
    keys?.secretKey.fill(0);
    nativePrivate?.fill(0);
  }
}

async function signingCase(binary, paths, suite, group, input, expected) {
  const secretKey = decode(input.sk, 96);
  const message = decode(input.message);
  const context = decode(input.context);
  assert(message.length >= 1 && message.length <= 8192);
  assert(context.length <= 255);
  const signature = decode(expected.signature, 16224);
  const entropy = group.deterministic ? false : decode(input.additionalRandomness, 24);
  assert.equal(Object.hasOwn(input, 'additionalRandomness'), !group.deterministic);
  let privateDer;
  try {
    const publicKey = Buffer.from(suite.algorithm.getPublicKey(secretKey));
    assert.equal(publicKey.length, 48);
    const generated = suite.algorithm.sign(message, secretKey, { context, extraEntropy: entropy });
    assert(Buffer.from(generated).equals(signature), 'Noble signature differs');
    privateDer = Buffer.concat([Buffer.from(`3072020100300b06096086480165030403${suite.oidByte}0460`, 'hex'), secretKey]);
    await writeFile(paths.private, privateDer);
    await writeFile(paths.public, Buffer.concat([Buffer.from(`3040300b06096086480165030403${suite.oidByte}033100`, 'hex'), publicKey]));
    await writeFile(paths.message, message);
    nativeSuccess(binary, ['pkeyutl', '-sign', '-provider', 'default', '-keyform', 'DER', '-inkey', paths.private, '-rawin', '-in', paths.message, '-out', paths.signature, '-pkeyopt', `hexcontext-string:${context.toString('hex')}`, '-pkeyopt', group.deterministic ? 'deterministic:1' : `hextest-entropy:${entropy.toString('hex')}`]);
    const nativeSignature = await readFile(paths.signature);
    assert(nativeSignature.equals(signature), 'Native signature differs');
    assert.equal(suite.algorithm.verify(nativeSignature, message, publicKey, { context }), true, 'Noble rejected native signature');
    await writeFile(paths.signature, generated);
    const verdict = native(binary, ['pkeyutl', '-verify', '-provider', 'default', '-pubin', '-keyform', 'DER', '-inkey', paths.public, '-rawin', '-in', paths.message, '-sigfile', paths.signature, '-pkeyopt', `hexcontext-string:${context.toString('hex')}`]);
    const output = verdict.stdout + verdict.stderr;
    assert(verdict.status === 0 && output.includes('Signature Verified Successfully') && !output.includes('Signature Verification Failure'), 'OpenSSL rejected Noble signature');
    return { suite: suite.name, tgId: group.tgId, tcId: input.tcId, mode: group.deterministic ? 'deterministic' : 'hedged with NIST-supplied randomness', messageBytes: message.length, contextBytes: context.length, randomnessBytes: group.deterministic ? 0 : entropy.length, signatureBytes: generated.length, nobleSignatureMatches: true, nativeSignatureMatches: true, nobleVerifiedNative: true, nativeVerifiedNoble: true, signatureSha256: sha256(signature), publicKeySha256: sha256(publicKey) };
  } finally {
    secretKey.fill(0);
    privateDer?.fill(0);
    if (entropy) entropy.fill(0);
  }
}

export async function checkKeygenSigning({ openssl = 'openssl', cache = join(directory, '.cache/nist-slh-keygen-signing'), offline = false, progress = () => {} } = {}) {
  const nativeImplementation = await nativeInfo(openssl);
  const sourceSha256 = await sourceHashes();
  const moduleUrl = new URL(import.meta.resolve('@noble/post-quantum/slh-dsa.js'));
  const packageInfo = JSON.parse(await readFile(new URL('./package.json', moduleUrl), 'utf8'));
  assert.equal(packageInfo.version, '0.7.1');
  const implementation = { package: '@noble/post-quantum', version: packageInfo.version, moduleSha256: sha256(await readFile(moduleUrl)) };
  const documents = await corpus(resolve(cache), offline);
  const keygenPrompt = documents['keyGen/prompt.json'];
  const signingPrompt = documents['sigGen/prompt.json'];
  assert.deepEqual(keygenPrompt.testGroups.filter(value => suites.some(suite => suite.name === value.parameterSet)).map(value => value.tgId), [5, 6]);
  assert.deepEqual(signingPrompt.testGroups.filter(value => suites.some(suite => suite.name === value.parameterSet) && value.signatureInterface === 'external' && value.preHash === 'pure').map(value => value.tgId), [21, 27, 57, 63]);
  const keygen = [], signing = [];
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-slh-generation-'));
  try {
    await chmod(temporary, 0o700);
    assert.equal((await stat(temporary)).mode & 0o777, 0o700);
    const paths = Object.fromEntries(['private', 'public', 'message', 'signature'].map(name => [name, join(temporary, name)]));
    for (const path of Object.values(paths)) await writeFile(path, new Uint8Array(), { flag: 'wx', mode: 0o600 });
    for (const suite of suites) {
      const keygenGroup = group(keygenPrompt, suite.keygenGroup, suite.firstKeygenCase, 10);
      const expectedKeys = group(documents['keyGen/expectedResults.json'], suite.keygenGroup, suite.firstKeygenCase, 10);
      assert.equal(keygenGroup.parameterSet, suite.name);
      assert.equal(keygenGroup.testType, 'AFT');
      for (let index = 0; index < keygenGroup.tests.length; index++) {
        const input = keygenGroup.tests[index];
        progress(`${suite.name}: keyGen case ${input.tcId}`);
        keygen.push(await keygenCase(nativeImplementation.binary, paths, suite, input, expectedKeys.tests[index]));
      }
      for (const [id, firstCase, deterministic] of suite.signingGroups) {
        const signingGroup = group(signingPrompt, id, firstCase, 7);
        const expectedSignatures = group(documents['sigGen/expectedResults.json'], id, firstCase, 7);
        assert.equal(signingGroup.parameterSet, suite.name);
        assert.equal(signingGroup.testType, 'AFT');
        assert.equal(signingGroup.signatureInterface, 'external');
        assert.equal(signingGroup.preHash, 'pure');
        assert.equal(signingGroup.deterministic, deterministic);
        for (let index = 0; index < signingGroup.tests.length; index++) {
          const input = signingGroup.tests[index];
          progress(`${suite.name}: sigGen ${deterministic ? 'deterministic' : 'hedged'} case ${input.tcId}`);
          signing.push(await signingCase(nativeImplementation.binary, paths, suite, signingGroup, input, expectedSignatures.tests[index]));
        }
      }
    }
    for (const path of Object.values(paths)) assert.equal((await stat(path)).mode & 0o777, 0o600);
  } finally {
    await rm(temporary, { recursive: true, force: true });
  }
  assert.equal(keygen.length, 20);
  assert.equal(signing.length, 28);
  assert.deepEqual(await sourceHashes(), sourceSha256, 'Runner source changed during validation');
  assert.equal(sha256(await readFile(nativeImplementation.binary)), nativeImplementation.evidence.binarySha256);
  assert.equal(sha256(await readFile(moduleUrl)), implementation.moduleSha256);
  return {
    version: 'brainchain.pq-keygen-signing.v1', recordedAt: new Date().toISOString(), result: 'passed',
    scope: 'Pinned NIST sample keyGen and external Pure sigGen cases for two SLH-DSA-192s parameter sets',
    input: { repository: 'https://github.com/usnistgov/ACVP-Server', revision, vsId: 53, files: sources, keygenGroups: [5, 6], signingGroups: [21, 27, 57, 63], signatureInterface: 'external', preHash: 'pure', framing: 'Exact vector context passed to both public Pure interfaces; OpenSSL default message encoding remains enabled' },
    implementation, native: { ...nativeImplementation.evidence, testedOptions: { keygen: 'hexseed (72 public NIST test bytes)', deterministicSigning: 'deterministic:1', hedgedSigning: 'hextest-entropy (24 public NIST test bytes)', context: 'hexcontext-string' } },
    runtime: { node: process.version }, sourceSha256,
    summary: suites.map(suite => ({ suite: suite.name, keygenCases: keygen.filter(value => value.suite === suite.name).length, keygenNobleExactPublicAndPrivate: 10, keygenNativeExactPublicAndPrivate: 10, deterministicSigningCases: 7, hedgedSigningCases: 7, nobleExactSignatures: 14, nativeExactSignatures: 14, independentCrossVerifications: 28 })),
    keygen, signing,
    custody: { material: 'Official public NIST sample seeds and test keys only; no operator or account keys', cachedCorpora: 'Full pinned public corpora in ignored .cache directory; no key bytes in this report', nativeDirectoryMode: '0700', nativeFileMode: '0600', temporaryDirectoryRemoved: true },
    limitations: [
      'These 20 key-generation and 28 signature-generation sample cases are not a full ACVP validation, NIST certification, audit or security proof.',
      'Both implementations reproduce supplied seeds and signing randomness. Production entropy generation and randomized-signing distributions are not tested.',
      'OpenSSL test-entropy is explicitly a test-only option. No FIPS-module approval or validation claim is made.',
      'Only the two specified 192s parameter sets and external Pure signing groups are covered. Internal and HashSLH-DSA signing interfaces and all other parameter sets are excluded explicitly.',
      'The OpenSSL executable hash does not pin its shared libraries, compiler or operating system; JavaScript module and lockfile hashes do not independently audit dependencies.',
      'Public test-key buffers are overwritten where retained by this runner and native temporary files are removed in finally. Garbage-collected copies and filesystem remnants are not guaranteed erased; abrupt termination can bypass cleanup.',
      'No onchain SLH-DSA account, production latency, gas cost or whole-chain quantum resistance is established. The deployed ML-DSA account is unchanged.',
    ],
    sources: [
      'https://pages.nist.gov/ACVP/draft-livelsberger-acvp-slh-dsa.html',
      'https://docs.openssl.org/3.6/man7/EVP_PKEY-SLH-DSA/',
      'https://docs.openssl.org/3.6/man7/EVP_SIGNATURE-SLH-DSA/',
      'https://github.com/openssl/openssl/blob/openssl-3.6.3/test/recipes/30-test_evp_data/evppkey_slh_dsa_keygen.txt',
      'https://www.rfc-editor.org/rfc/rfc9909.html',
    ],
  };
}

async function main() {
  const { values } = parseArgs({ options: { openssl: { type: 'string', default: 'openssl' }, cache: { type: 'string' }, out: { type: 'string', default: join(directory, 'reports/keygen-signing.json') }, offline: { type: 'boolean', default: false } } });
  const output = resolve(values.out);
  try {
    await access(output);
    throw Object.assign(new Error('Report already exists'), { code: 'REPORT_EXISTS' });
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
  const report = await checkKeygenSigning({ ...values, progress: message => process.stderr.write(`${message}\n`) });
  await mkdir(dirname(output), { recursive: true });
  await writeFile(output, `${JSON.stringify(report, null, 2)}\n`, { flag: 'wx', mode: 0o644 });
  console.log(JSON.stringify({ result: report.result, summary: report.summary }));
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch(error => {
    if (error.code === 'NATIVE_UNAVAILABLE') console.error('OpenSSL with SLH-DSA support is required; select its binary with --openssl PATH.');
    else if (['REPORT_EXISTS', 'EEXIST'].includes(error.code)) console.error('Output or cache file already exists; choose a fresh --out path. Nothing was overwritten.');
    else console.error('Key generation or signing validation failed. Check pinned sources, native capability and output arguments. No successful report was written.');
    process.exitCode = 1;
  });
}
