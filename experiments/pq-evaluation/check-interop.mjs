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
const sha256 = value => createHash('sha256').update(value).digest('hex');
const suites = [
  { name: 'SLH-DSA-SHA2-192s', algorithm: slh_dsa_sha2_192s, oid: '2.16.840.1.101.3.4.3.22', prefix: '3040300b0609608648016503040316033100' },
  { name: 'SLH-DSA-SHAKE-192s', algorithm: slh_dsa_shake_192s, oid: '2.16.840.1.101.3.4.3.28', prefix: '3040300b060960864801650304031c033100' },
];

async function sourceHashes() {
  const hashes = {};
  for (const name of ['check-interop.mjs', 'check-vectors.mjs', 'package.json', 'package-lock.json', 'reports/benchmark.json']) {
    hashes[name] = sha256(await readFile(join(directory, name)));
  }
  return hashes;
}

function decode(hex, bytes) {
  assert(typeof hex === 'string' && /^[a-f0-9]+$/.test(hex) && hex.length === bytes * 2, 'Unexpected fixture encoding');
  return Buffer.from(hex, 'hex');
}

function mutate(bytes) {
  const changed = Buffer.from(bytes);
  changed[Math.floor(changed.length / 2)] ^= 1;
  return changed;
}

async function privateFile(path, bytes = new Uint8Array()) {
  await writeFile(path, bytes, { flag: 'wx', mode: 0o600 });
  assert.equal((await stat(path)).mode & 0o777, 0o600, 'Temporary file permissions differ');
}

async function verifyFixture(binary, temporary, suite, origin, publicKey, signature, message, context) {
  const prefix = Buffer.from(suite.prefix, 'hex');
  const spki = Buffer.concat([prefix, publicKey]);
  const keyPath = join(temporary, `${origin}-public.der`);
  await privateFile(keyPath, spki);
  const checks = [];
  const cases = [
    ['valid', message, context, signature, true],
    ['mutated-message', mutate(message), context, signature, false],
    ['wrong-context', message, mutate(context), signature, false],
    ['mutated-signature', message, context, mutate(signature), false],
  ];
  for (const [name, candidateMessage, candidateContext, candidateSignature, expected] of cases) {
    const messagePath = join(temporary, `${origin}-${name}.message`);
    const signaturePath = join(temporary, `${origin}-${name}.signature`);
    await privateFile(messagePath, candidateMessage);
    await privateFile(signaturePath, candidateSignature);
    const noble = suite.algorithm.verify(candidateSignature, candidateMessage, publicKey, { context: candidateContext });
    const verdict = native(binary, ['pkeyutl', '-verify', '-provider', 'default', '-pubin', '-keyform', 'DER', '-inkey', keyPath, '-rawin', '-in', messagePath, '-sigfile', signaturePath, '-pkeyopt', `hexcontext-string:${candidateContext.toString('hex')}`]);
    const output = verdict.stdout + verdict.stderr;
    const accepted = verdict.status === 0 && output.includes('Signature Verified Successfully') && !output.includes('Signature Verification Failure');
    const rejected = verdict.status === 1 && output.includes('Signature Verification Failure') && !output.includes('Signature Verified Successfully');
    assert(accepted || rejected, 'Native verifier did not return a signature verdict');
    assert.equal(noble, expected, 'Noble verdict differs');
    assert.equal(accepted, expected, 'OpenSSL verdict differs');
    checks.push({ case: name, expected, noble, openssl: accepted });
  }
  return {
    origin,
    verifiedBy: origin === 'noble' ? 'OpenSSL' : '@noble/post-quantum',
    publicKeyHex: publicKey.toString('hex'),
    signatureHex: signature.toString('hex'),
    publicKeyBytes: publicKey.length,
    signatureBytes: signature.length,
    hashes: { publicKeySha256: sha256(publicKey), signatureSha256: sha256(signature), spkiSha256: sha256(spki) },
    checks,
  };
}

export async function checkInterop({ openssl = 'openssl' } = {}) {
  const nativeImplementation = await nativeInfo(openssl);
  const sourceSha256 = await sourceHashes();
  const moduleUrl = new URL(import.meta.resolve('@noble/post-quantum/slh-dsa.js'));
  const packageInfo = JSON.parse(await readFile(new URL('./package.json', moduleUrl), 'utf8'));
  assert.equal(packageInfo.version, '0.7.1');
  const implementation = { package: '@noble/post-quantum', version: packageInfo.version, moduleSha256: sha256(await readFile(moduleUrl)) };
  const benchmark = JSON.parse(await readFile(join(directory, 'reports/benchmark.json'), 'utf8'));
  assert.equal(benchmark.result, 'passed');
  assert.equal(benchmark.implementation.version, packageInfo.version);
  const message = decode(benchmark.input.payloadHex, 32);
  const context = Buffer.from('BrainChain/PQ-evaluation/intent/v1');
  assert.equal(sha256('BrainChain offline PQ evaluation: synthetic agent intent v1'), message.toString('hex'));
  assert.equal(benchmark.input.contextHex, context.toString('hex'));
  const results = [];
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-slh-interop-'));
  await chmod(temporary, 0o700);
  try {
    assert.equal((await stat(temporary)).mode & 0o777, 0o700);
    for (const suite of suites) {
      const suiteDirectory = join(temporary, suite.name);
      await mkdir(suiteDirectory, { mode: 0o700 });
      const prior = benchmark.suites.find(entry => entry.suite === suite.name);
      assert(prior, 'Benchmark fixture missing');
      const nobleFixture = await verifyFixture(nativeImplementation.binary, suiteDirectory, suite, 'noble', decode(prior.publicFixture.publicKeyHex, 48), decode(prior.publicFixture.signatureHex, 16224), message, context);

      const privatePath = join(suiteDirectory, 'ephemeral-private.der');
      const publicPath = join(suiteDirectory, 'exported-public.der');
      const messagePath = join(suiteDirectory, 'signing.message');
      const signaturePath = join(suiteDirectory, 'native.signature');
      for (const path of [privatePath, publicPath, signaturePath]) await privateFile(path);
      await privateFile(messagePath, message);
      for (const args of [
        ['genpkey', '-algorithm', suite.name, '-provider', 'default', '-outform', 'DER', '-out', privatePath],
        ['pkey', '-provider', 'default', '-inform', 'DER', '-in', privatePath, '-pubout', '-outform', 'DER', '-out', publicPath],
        ['pkeyutl', '-sign', '-provider', 'default', '-keyform', 'DER', '-inkey', privatePath, '-rawin', '-in', messagePath, '-out', signaturePath, '-pkeyopt', `hexcontext-string:${context.toString('hex')}`],
      ]) assert.equal(native(nativeImplementation.binary, args).status, 0, 'Native key generation or signing failed');
      assert.equal((await stat(privatePath)).mode & 0o777, 0o600);
      const publicDer = await readFile(publicPath);
      const prefix = Buffer.from(suite.prefix, 'hex');
      assert.equal(publicDer.length, prefix.length + 48, 'Unexpected SPKI size');
      assert(publicDer.subarray(0, prefix.length).equals(prefix), 'Unexpected SPKI algorithm or framing');
      const signature = await readFile(signaturePath);
      assert.equal(signature.length, 16224);
      const opensslFixture = await verifyFixture(nativeImplementation.binary, suiteDirectory, suite, 'openssl', publicDer.subarray(prefix.length), signature, message, context);
      results.push({ suite: suite.name, oid: suite.oid, fixtures: [nobleFixture, opensslFixture] });
    }
  } finally {
    await rm(temporary, { recursive: true, force: true });
  }
  assert.deepEqual(await sourceHashes(), sourceSha256, 'Interop inputs changed during execution');
  assert.equal(sha256(await readFile(nativeImplementation.binary)), nativeImplementation.evidence.binarySha256);
  assert.equal(sha256(await readFile(moduleUrl)), implementation.moduleSha256);
  return {
    version: 'brainchain.pq-interop.v1', recordedAt: new Date().toISOString(), result: 'passed',
    scope: 'Generated-key two-way Pure SLH-DSA interoperability; no transactions',
    implementation, native: nativeImplementation.evidence, runtime: { node: process.version }, sourceSha256,
    input: { payloadHex: message.toString('hex'), payloadBytes: message.length, contextHex: context.toString('hex'), contextBytes: context.length, messageSha256: sha256(message), contextSha256: sha256(context), framing: 'Public Pure interfaces, explicit identical context and default OpenSSL message encoding; not HashSLH-DSA' },
    summary: results.map(entry => ({ suite: entry.suite, directions: 2, cases: 8, acceptedCases: 2, rejectedCases: 6, nobleMatches: 8, opensslMatches: 8 })),
    suites: results,
    custody: { nativeDirectoryMode: '0700', nativeFileMode: '0600', temporaryDirectoryRemoved: true, nativePrivateKeyReadIntoNode: false, retainedPrivateMaterial: false },
    limitations: [
      'Noble signatures reuse the exact synthetic generated-key fixtures retained by the benchmark; OpenSSL generates a fresh ephemeral key for each suite.',
      'Four public fixtures and specified alterations establish observed interoperability only, not full FIPS conformance, NIST validation, an audit or a security proof.',
      'The OpenSSL executable hash and version do not reproduce or audit its shared libraries, compiler or operating system.',
      'Temporary native private files are removed in finally on normal completion and caught failures. Filesystem deletion is not guaranteed secure erasure; process termination or power loss can bypass cleanup.',
      'No onchain SLH-DSA account, gas measurement or whole-chain quantum resistance is established. The deployed ML-DSA account is unchanged.',
    ],
    sources: [
      'https://docs.openssl.org/3.6/man1/openssl-pkeyutl/',
      'https://docs.openssl.org/3.6/man7/EVP_SIGNATURE-SLH-DSA/',
      'https://www.rfc-editor.org/rfc/rfc9909.html',
    ],
  };
}

async function main() {
  const { values } = parseArgs({ options: { openssl: { type: 'string', default: 'openssl' }, out: { type: 'string', default: join(directory, 'reports/interop.json') } } });
  const output = resolve(values.out);
  try {
    await access(output);
    throw Object.assign(new Error('Report already exists'), { code: 'REPORT_EXISTS' });
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
  const report = await checkInterop(values);
  await mkdir(dirname(output), { recursive: true });
  await writeFile(output, `${JSON.stringify(report, null, 2)}\n`, { flag: 'wx', mode: 0o644 });
  console.log(JSON.stringify({ result: report.result, summary: report.summary }));
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch(error => {
    if (error.code === 'NATIVE_UNAVAILABLE') console.error('OpenSSL with SLH-DSA support is required; select its binary with --openssl PATH.');
    else if (['REPORT_EXISTS', 'EEXIST'].includes(error.code)) console.error('Output already exists; choose a fresh --out path. Nothing was overwritten.');
    else console.error('Interoperability check failed. No successful report was written; check dependencies, benchmark fixtures, native capability and output arguments.');
    process.exitCode = 1;
  });
}
