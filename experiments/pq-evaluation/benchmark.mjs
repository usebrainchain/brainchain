import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { access, mkdir, readFile, writeFile } from 'node:fs/promises';
import { cpus } from 'node:os';
import { dirname, resolve } from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { ml_dsa65 } from '@noble/post-quantum/ml-dsa.js';
import { slh_dsa_sha2_192s, slh_dsa_shake_192s } from '@noble/post-quantum/slh-dsa.js';

const directory = dirname(fileURLToPath(import.meta.url));
const suites = [
  ['ML-DSA-65', ml_dsa65, 1952, 3309],
  ['SLH-DSA-SHA2-192s', slh_dsa_sha2_192s, 48, 16224],
  ['SLH-DSA-SHAKE-192s', slh_dsa_shake_192s, 48, 16224],
];
const payloadText = 'BrainChain offline PQ evaluation: synthetic agent intent v1';
const contextText = 'BrainChain/PQ-evaluation/intent/v1';
const sha256 = value => createHash('sha256').update(value).digest('hex');

function timed(operation) {
  const start = performance.now();
  const value = operation();
  return { value, milliseconds: performance.now() - start };
}

function statistics(samples) {
  const sorted = [...samples].sort((a, b) => a - b);
  const middle = Math.floor(sorted.length / 2);
  return {
    samplesMs: samples,
    minMs: sorted[0],
    medianMs: sorted.length % 2 ? sorted[middle] : (sorted[middle - 1] + sorted[middle]) / 2,
    meanMs: samples.reduce((sum, value) => sum + value, 0) / samples.length,
    maxMs: sorted.at(-1),
  };
}

function round(signer, message, context, expectedPublicKeyBytes, expectedSignatureBytes) {
  let keys;
  try {
    const keygen = timed(() => signer.keygen());
    keys = keygen.value;
    const signing = timed(() => signer.sign(message, keys.secretKey, { context }));
    const signature = signing.value;
    const verification = timed(() => signer.verify(signature, message, keys.publicKey, { context }));
    assert.equal(verification.value, true, 'generated signature was rejected');
    assert.equal(keys.publicKey.length, expectedPublicKeyBytes, 'unexpected public key length');
    assert.equal(signature.length, expectedSignatureBytes, 'unexpected signature length');

    const mutatedMessage = Uint8Array.from(message);
    mutatedMessage[0] ^= 1;
    const mutatedSignature = Uint8Array.from(signature);
    mutatedSignature[Math.floor(signature.length / 2)] ^= 1;
    const wrongContext = Uint8Array.from(context);
    wrongContext[0] ^= 1;
    assert.equal(signer.verify(signature, mutatedMessage, keys.publicKey, { context }), false, 'mutated message was accepted');
    assert.equal(signer.verify(mutatedSignature, message, keys.publicKey, { context }), false, 'mutated signature was accepted');
    assert.equal(signer.verify(signature, message, keys.publicKey, { context: wrongContext }), false, 'wrong context was accepted');

    return {
      keygenMs: keygen.milliseconds,
      signMs: signing.milliseconds,
      verifyMs: verification.milliseconds,
      publicKeyBytes: keys.publicKey.length,
      signatureBytes: signature.length,
      publicFixture: {
        publicKeyHex: Buffer.from(keys.publicKey).toString('hex'),
        signatureHex: Buffer.from(signature).toString('hex'),
      },
    };
  } finally {
    keys?.secretKey.fill(0);
  }
}

export async function benchmark({ samples = 3, warmup = 1, progress = () => {} } = {}) {
  assert(Number.isSafeInteger(samples) && samples >= 3 && samples <= 50, 'samples must be between 3 and 50');
  assert(Number.isSafeInteger(warmup) && warmup >= 1 && warmup <= 5, 'warmup must be between 1 and 5');
  const packagePath = new URL('./package.json', import.meta.resolve('@noble/post-quantum/ml-dsa.js'));
  const installed = JSON.parse(await readFile(packagePath, 'utf8'));
  assert.equal(installed.version, '0.7.1', 'unexpected implementation version');
  const hashes = {};
  for (const name of ['benchmark.mjs', 'package.json', 'package-lock.json']) {
    hashes[name] = sha256(await readFile(resolve(directory, name)));
  }
  const message = Buffer.from(sha256(payloadText), 'hex');
  const context = new TextEncoder().encode(contextText);
  const results = [];

  for (const [name, signer, publicKeyBytes, signatureBytes] of suites) {
    progress(`${name}: ${warmup} warmup round(s)`);
    for (let index = 0; index < warmup; index++) round(signer, message, context, publicKeyBytes, signatureBytes);
    const rounds = [];
    for (let index = 0; index < samples; index++) {
      progress(`${name}: measured round ${index + 1}/${samples}`);
      rounds.push(round(signer, message, context, publicKeyBytes, signatureBytes));
    }
    results.push({
      suite: name,
      publicKeyBytes: rounds[0].publicKeyBytes,
      signatureBytes: rounds[0].signatureBytes,
      publicKeyAndSignatureBytes: rounds[0].publicKeyBytes + rounds[0].signatureBytes,
      keygen: statistics(rounds.map(value => value.keygenMs)),
      sign: statistics(rounds.map(value => value.signMs)),
      verify: statistics(rounds.map(value => value.verifyMs)),
      checks: {
        validSignatures: samples,
        mutatedMessageRejected: samples,
        mutatedSignatureRejected: samples,
        wrongContextRejected: samples,
        warmupChecksPassed: warmup,
      },
      publicFixture: rounds.at(-1).publicFixture,
    });
  }

  return {
    version: 1,
    recordedAt: new Date().toISOString(),
    result: 'passed',
    scope: 'offline single-implementation microbenchmark',
    implementation: { package: '@noble/post-quantum', version: installed.version },
    runtime: { node: process.version, v8: process.versions.v8, platform: process.platform, arch: process.arch, cpu: cpus()[0]?.model ?? 'unknown' },
    sourceSha256: hashes,
    methodology: {
      warmupRoundsPerSuite: warmup,
      measuredRoundsPerSuite: samples,
      timer: 'node:perf_hooks performance.now; milliseconds',
      order: 'sequential suites; each round performs fresh keygen, sign, then verify',
      keygen: 'default CSPRNG key generation included in timed operation; fresh ephemeral key per round',
      signing: 'pure signature API with explicit context and default hedged randomness included in timed operation',
      verification: 'positive signature verification only; assertions, negative checks and hex encoding excluded from timings',
      cleanup: 'returned secret key buffer overwritten in finally; JavaScript garbage collector and internal copies prevent a guaranteed memory-erasure claim',
    },
    input: { payloadText, payloadHash: 'SHA-256', payloadHex: message.toString('hex'), payloadBytes: message.length, contextText, contextHex: Buffer.from(context).toString('hex') },
    suites: results,
    limitations: [
      'One JavaScript implementation on one host. Timings are local observations, not chain throughput or production latency estimates.',
      'Raw public key and signature byte lengths exclude ABI encoding, expanded verifier keys, envelopes, transactions and data-availability costs. No EVM fee estimate is made.',
      'This run is not independent FIPS validation, an implementation audit, or evidence of an onchain SLH-DSA account.',
      'The original ML-DSA account and its deployment are unchanged. This harness sends no transactions and uses no retained account keys.',
      'Synthetic public fixtures contain no private key or seed. Negative checks cover three specified alterations, not exhaustive adversarial validation.',
    ],
    sources: [
      'https://github.com/paulmillr/noble-post-quantum/blob/0.7.1/README.md',
      'https://csrc.nist.gov/pubs/fips/204/final',
      'https://csrc.nist.gov/pubs/fips/205/final',
    ],
  };
}

async function main() {
  const options = { samples: 3, warmup: 1, out: resolve(directory, 'reports/benchmark.json') };
  const args = process.argv.slice(2);
  for (let index = 0; index < args.length; index += 2) {
    const option = args[index];
    assert(['--samples', '--warmup', '--out'].includes(option) && args[index + 1], 'expected --samples, --warmup or --out with a value');
    options[option.slice(2)] = option === '--out' ? resolve(args[index + 1]) : Number(args[index + 1]);
  }
  try {
    await access(options.out);
    throw new Error('report already exists; choose a fresh --out path');
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
  const report = await benchmark({ ...options, progress: message => process.stderr.write(`${message}\n`) });
  await mkdir(dirname(options.out), { recursive: true });
  await writeFile(options.out, `${JSON.stringify(report, null, 2)}\n`, { flag: 'wx', mode: 0o644 });
  process.stdout.write(`${JSON.stringify({ result: report.result, suites: report.suites.map(({ suite, publicKeyBytes, signatureBytes, keygen, sign, verify }) => ({ suite, publicKeyBytes, signatureBytes, medianMs: { keygen: keygen.medianMs, sign: sign.medianMs, verify: verify.medianMs } })) }, null, 2)}\n`);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch(() => {
    process.stderr.write('Benchmark failed; no report was overwritten. Check arguments, output path and pinned dependencies.\n');
    process.exitCode = 1;
  });
}
