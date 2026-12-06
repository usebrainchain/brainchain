import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { once } from 'node:events';
import { lstat, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { slh_dsa_sha2_192s as slh } from '@noble/post-quantum/slh-dsa.js';
import { Interface, JsonRpcProvider, Wallet, ZeroAddress, getBytes, hexlify, keccak256, parseEther, toQuantity } from 'ethers';
import solc from 'solc';
import { DIGEST_CONTEXT, transcript } from './transcript.mjs';

const root = fileURLToPath(new URL('./', import.meta.url));
const chainId = 31339n, gasLimit = 80_000_000n, blockGasLimit = 100_000_000n, gasPrice = 1_000_000_000n;
const hash = data => createHash('sha256').update(data).digest('hex');
const nativeEnv = { PATH: '/usr/bin:/bin:/usr/sbin:/sbin', LC_ALL: 'C', OPENSSL_CONF: '/dev/null' };
const settings = { optimizer: { enabled: true, runs: 200 }, viaIR: false, evmVersion: 'cancun', metadata: { bytecodeHash: 'none', appendCBOR: false }, outputSelection: { 'src/SlhDsaSha2192s.sol': { SlhDsaSha2192s: ['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object'] } } };
let phase = 'inputs';
function native(binary, args) {
  const result = spawnSync(binary, args, { env: nativeEnv, timeout: 30000, maxBuffer: 1024 * 1024, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  assert(!result.error && result.signal === null, 'Native invocation failed'); return result;
}
async function record(upstream) {
  const paths = ['probe.mjs', 'prepare-vectors.mjs', 'transcript.mjs', 'transcript.test.mjs', 'src/SlhDsaSha2192s.sol', 'package.json', 'package-lock.json', 'vectors.json', 'upstream.json', ...upstream.files.map(file => file.path)];
  return Promise.all(paths.map(async path => {
    const bytes = await readFile(join(root, path)), sha256 = hash(bytes), pinned = upstream.files.find(file => file.path === path);
    if (pinned) { assert.equal(bytes.length, pinned.bytes); assert.equal(sha256, pinned.sha256); assert.equal(createHash('sha1').update(`blob ${bytes.length}\0`).update(bytes).digest('hex'), pinned.gitBlobSha); }
    return { path, bytes: bytes.length, sha256 };
  }));
}
async function portAvailable() {
  const server = createServer(); server.listen(0, '127.0.0.1'); await once(server, 'listening'); const { port } = server.address();
  await new Promise((resolve, reject) => server.close(error => error ? reject(error) : resolve())); return port;
}
async function stop(node) {
  if (!node?.pid || node.exitCode !== null || node.signalCode !== null) return;
  const exited = once(node, 'exit'), timer = setTimeout(() => node.kill('SIGKILL'), 2000); timer.unref(); node.kill('SIGTERM');
  try { await exited; } finally { clearTimeout(timer); }
}
function calldataCost(data) {
  const bytes = getBytes(data), zeroBytes = bytes.reduce((sum, byte) => sum + Number(byte === 0), 0);
  return { bytes: bytes.length, zeroBytes, intrinsicGas: 21000 + zeroBytes * 4 + (bytes.length - zeroBytes) * 16 };
}
function sameTranscript(actual, expected) {
  assert.equal(actual.shapeValid, expected.shapeValid); assert.equal(actual.valid, expected.valid);
  if (!expected.shapeValid) return;
  assert.equal(actual.digest, expected.digest); assert.equal(actual.tree.toString(), expected.tree); assert.equal(Number(actual.leaf), expected.leaf);
  assert.equal(actual.forsRoot, expected.forsRoot); assert.deepEqual([...actual.roots], expected.roots); assert.equal(Number(actual.chainSteps), expected.chainSteps);
}
async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: 'string', default: '/tmp/brainchain-anvil-1.5.1/anvil' }, openssl: { type: 'string', default: '/opt/homebrew/opt/openssl@3/bin/openssl' },
    out: { type: 'string', default: join(root, 'reports/verifier.json') },
  } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists; choose --out NEW_FILE'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  const anvil = await realpath(values.anvil), openssl = await realpath(values.openssl);
  const anvilVersion = native(anvil, ['--version']); assert.equal(anvilVersion.status, 0); assert(anvilVersion.stdout.includes('1.5.1-v1.5.1') && anvilVersion.stdout.includes('b0a9dd9ceda36f63e2326ce530c10e6916f4b8a2'));
  const opensslVersion = native(openssl, ['version']); assert.equal(opensslVersion.status, 0); assert(opensslVersion.stdout.startsWith('OpenSSL 3.'));
  const capability = native(openssl, ['list', '-signature-algorithms', '-provider', 'default']); assert.equal(capability.status, 0); assert(capability.stdout.includes('SLH-DSA-SHA2-192s'));
  const anvilSha256 = hash(await readFile(anvil)), opensslSha256 = hash(await readFile(openssl));
  const upstream = JSON.parse(await readFile(join(root, 'upstream.json'))); assert.equal(upstream.modified, false);
  const sources = await record(upstream);
  const compilerBinarySha256 = hash(await readFile(join(root, 'node_modules/solc/soljson.js')));
  assert(solc.version().startsWith('0.8.28+commit.7893614a'));
  const dependencies = [];
  for (const [name, wanted] of [['@noble/post-quantum', '0.7.1'], ['ethers', '6.17.0'], ['solc', '0.8.28']]) {
    const bytes = await readFile(join(root, 'node_modules', name, 'package.json')), pkg = JSON.parse(bytes); assert.equal(pkg.version, wanted);
    dependencies.push({ package: name, version: pkg.version, packageSha256: hash(bytes) });
  }
  const nobleSourceSha256 = hash(await readFile(join(root, 'node_modules/@noble/post-quantum/slh-dsa.js')));
  const vectorBytes = await readFile(join(root, 'vectors.json'));
  assert.equal(hash(vectorBytes), 'a3f1ea7f80a1451a66dc70d9cd0cfc7b8e8f3cbd26e717280453e3bca6bc14c5', 'Pinned extracted vector fixture changed');
  const vectors = JSON.parse(vectorBytes);
  assert.equal(vectors.revision, 'c719d09ba78c58c8a2083f0967c23fafb2e088bc');
  assert.deepEqual(vectors.group, { tgId: 21, parameterSet: 'SLH-DSA-SHA2-192s', signatureInterface: 'external', preHash: 'pure' });
  assert.deepEqual(vectors.cases.map(item => item.tcId), Array.from({ length: 14 }, (_, i) => 281 + i));
  assert.deepEqual(vectors.cases.filter(item => item.expected).map(item => item.tcId), [282, 288]);
  const cases = vectors.cases.map(item => ({ name: `NIST-${item.tcId}`, origin: 'NIST ACVP official sample', tcId: item.tcId, key: Buffer.from(item.pk, 'hex'), signature: Buffer.from(item.signature, 'hex'), message: Buffer.from(item.message, 'hex'), context: Buffer.from(item.context, 'hex'), expected: item.expected }));
  phase = 'fresh-public-fixture';
  const pair = slh.keygen(); const payload = randomBytes(32), maxContext = Buffer.alloc(255, 0xa5);
  let fixedSignature, maxContextSignature;
  try { fixedSignature = slh.sign(payload, pair.secretKey, { context: DIGEST_CONTEXT }); maxContextSignature = slh.sign(payload, pair.secretKey, { context: maxContext }); }
  finally { pair.secretKey.fill(0); }
  const fixture = { name: 'fresh fixed-context 32-byte payload', origin: 'fresh generated key; private bytes discarded', key: Buffer.from(pair.publicKey), signature: Buffer.from(fixedSignature), message: payload, context: DIGEST_CONTEXT, expected: true };
  cases.push(fixture, { ...fixture, name: 'valid255-byte context', signature: Buffer.from(maxContextSignature), context: maxContext });
  const change = bytes => { const changed = Buffer.from(bytes); changed[0] ^= 1; return changed; };
  for (const [name, field] of [['changed message', 'message'], ['changed context', 'context'], ['changed public seed', 'key'], ['changed signature R', 'signature']]) cases.push({ ...fixture, name, [field]: change(fixture[field]), expected: false });
  for (const [name, offset] of [['changed FORS secret', 24], ['changed WOTS value', 6144], ['changed XMSS authentication node', 7368]]) {
    const signature = Buffer.from(fixedSignature); signature[offset] ^= 1; cases.push({ ...fixture, name, signature, expected: false });
  }
  const changedRoot = Buffer.from(pair.publicKey); changedRoot[24] ^= 1; cases.push({ ...fixture, name: 'changed public root', key: changedRoot, expected: false });
  cases.push({ ...fixture, name: 'double Pure framing', message: Buffer.concat([Buffer.from([0, DIGEST_CONTEXT.length]), DIGEST_CONTEXT, payload]), expected: false });
  for (const [name, change] of [
    ['short key', { key: fixture.key.subarray(0, 47) }], ['extended key', { key: Buffer.concat([fixture.key, Buffer.from([0])]) }],
    ['short signature', { signature: fixture.signature.subarray(0, 16223) }], ['extended signature', { signature: Buffer.concat([fixture.signature, Buffer.from([0])]) }],
    ['oversized context', { context: Buffer.alloc(256) }], ['oversized message', { message: Buffer.alloc(8193) }],
  ]) cases.push({ ...fixture, name, ...change, expected: false, shapePolicyOnly: true });
  for (const field of ['key', 'signature', 'message', 'context']) {
    cases.push({ ...fixture, name: `128 KiB ${field} rejected before memory copy`, [field]: Buffer.alloc(128 * 1024, 0xa5), expected: false, shapePolicyOnly: true, largePrecheck: true });
  }
  assert.equal(cases.length, 35);
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-slh-verifier-'));
  let node, provider;
  try {
    phase = 'independent-verification';
    async function checkNative(item) {
      await writeFile(join(temporary, 'public.der'), Buffer.concat([Buffer.from('3040300b0609608648016503040316033100', 'hex'), item.key]));
      await writeFile(join(temporary, 'signature.bin'), item.signature); await writeFile(join(temporary, 'message.bin'), item.message);
      const nativeResult = native(openssl, ['pkeyutl', '-verify', '-provider', 'default', '-pubin', '-keyform', 'DER', '-inkey', join(temporary, 'public.der'), '-rawin', '-in', join(temporary, 'message.bin'), '-sigfile', join(temporary, 'signature.bin'), '-pkeyopt', `hexcontext-string:${item.context.toString('hex')}`]);
      const text = nativeResult.stdout + nativeResult.stderr;
      const accepted = nativeResult.status === 0 && text.includes('Signature Verified Successfully') && !text.includes('Signature Verification Failure');
      const rejected = nativeResult.status === 1 && text.includes('Signature Verification Failure') && !text.includes('Signature Verified Successfully');
      assert(accepted || rejected, `${item.name}: Native verifier did not return a signature verdict`); assert.equal(accepted, item.expected, `${item.name}: OpenSSL`);
    }
    for (const item of cases) {
      item.transcript = transcript(item.key, item.signature, item.message, item.context); assert.equal(item.transcript.valid, item.expected, item.name);
      if (item.shapePolicyOnly) continue;
      assert.equal(slh.verify(item.signature, item.message, item.key, { context: item.context }), item.expected, `${item.name}: Noble`);
      await checkNative(item);
    }
    phase = 'compilation';
    const compiledSources = Object.fromEntries(await Promise.all(sources.filter(item => item.path.endsWith('.sol')).map(async item => [item.path, { content: await readFile(join(root, item.path), 'utf8') }])));
    const input = { language: 'Solidity', sources: compiledSources, settings }, result = JSON.parse(solc.compile(JSON.stringify(input)));
    assert.equal(result.errors?.filter(error => error.severity === 'error').length ?? 0, 0, 'Compiler errors');
    const compiled = result.contracts['src/SlhDsaSha2192s.sol'].SlhDsaSha2192s;
    const bytecode = '0x' + compiled.evm.bytecode.object, runtime = '0x' + compiled.evm.deployedBytecode.object, iface = new Interface(compiled.abi);
    assert(getBytes(bytecode).length <= 49152 && getBytes(runtime).length <= 24576);
    phase = 'isolated-local-node';
    const port = await portAvailable(), endpoint = `http://127.0.0.1:${port}`;
    node = spawn(anvil, ['--host', '127.0.0.1', '--port', String(port), '--chain-id', String(chainId), '--hardfork', 'cancun', '--gas-limit', String(blockGasLimit), '--base-fee', String(gasPrice), '--gas-price', String(gasPrice), '--no-priority-fee', '--accounts', '0', '--silent'], { cwd: temporary, env: nativeEnv, stdio: ['ignore', 'ignore', 'ignore'] });
    let spawnError, ready = false; node.on('error', error => { spawnError = error; });
    for (let attempt = 0; attempt < 100; attempt++) {
      if (spawnError) throw spawnError; assert.equal(node.exitCode, null, 'Anvil exited');
      try {
        const reply = await fetch(endpoint, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'eth_chainId', params: [] }), signal: AbortSignal.timeout(500) });
        const json = await reply.json(); assert.equal(BigInt(json.result), chainId); ready = true; break;
      } catch (error) { if (error.code === 'ERR_ASSERTION') throw error; await delay(100); }
    }
    assert(ready); provider = new JsonRpcProvider(endpoint, undefined, { batchMaxCount: 1, cacheTimeout: -1 }); provider.pollingInterval = 50;
    const nodeInfo = await provider.send('anvil_nodeInfo', []); assert.equal(nodeInfo.hardFork, 'Cancun'); assert.equal(nodeInfo.forkConfig.forkUrl, null); assert.equal(nodeInfo.environment.chainId, Number(chainId));
    const wallet = Wallet.createRandom().connect(provider); await provider.send('anvil_setBalance', [wallet.address, toQuantity(parseEther('100'))]);
    async function mined(to, data, limit = gasLimit, expectedStatus = 1) {
      assert.equal(BigInt(await provider.send('eth_chainId', [])), chainId);
      const nonce = Number(BigInt(await provider.send('eth_getTransactionCount', [wallet.address, 'pending'])));
      const tx = await wallet.sendTransaction({ chainId, type: 0, gasPrice, gasLimit: limit, nonce, to, data, value: 0n });
      for (let attempt = 0; attempt < 200; attempt++) {
        const receipt = await provider.send('eth_getTransactionReceipt', [tx.hash]); if (!receipt) { await delay(50); continue; }
        assert.equal(Number(BigInt(receipt.status)), expectedStatus, 'Unexpected local transaction status under its fixed gas envelope'); assert(BigInt(receipt.gasUsed) <= limit);
        assert.equal((await provider.send('eth_getBlockByNumber', [receipt.blockNumber, false])).hash, receipt.blockHash);
        const saved = await provider.send('eth_getTransactionByHash', [tx.hash]); assert.equal(saved.input, data.toLowerCase()); assert.equal(BigInt(saved.gas), limit);
        return { receipt, evidence: { transactionHash: tx.hash, blockHash: receipt.blockHash, blockNumber: Number(BigInt(receipt.blockNumber)), gasUsed: Number(BigInt(receipt.gasUsed)), signedGasLimit: Number(limit), status: expectedStatus } };
      }
      throw new Error('Local receipt timeout');
    }
    phase = 'calibration'; const calibration = await mined(ZeroAddress, '0x' + 'ab'.repeat(1024), 100000n); assert.equal(calibration.evidence.gasUsed, 37384);
    phase = 'deployment'; const deployed = await mined(null, bytecode, 10000000n), address = deployed.receipt.contractAddress;
    assert.equal(await provider.send('eth_getCode', [address, 'latest']), runtime);
    phase = 'full-transcript-gate';
    for (const item of cases) {
      const data = iface.encodeFunctionData('transcript', [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)]);
      const output = await provider.send('eth_call', [{ to: address, data, gas: toQuantity(gasLimit) }, 'latest']);
      sameTranscript(iface.decodeFunctionResult('transcript', output)[0], item.transcript);
    }
    console.log(JSON.stringify({ transcriptGate: 'passed', cases: cases.length }));
    phase = 'mined-verification'; const results = [];
    for (const item of cases) {
      const data = iface.encodeFunctionData('verifyPure', [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)]);
      const { evidence } = await mined(address, data);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]);
      assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed)); assert.equal(iface.decodeFunctionResult('verifyPure', trace.output)[0], item.expected, item.name);
      const calldata = calldataCost(data);
      if (item.largePrecheck) assert(evidence.gasUsed - calldata.intrinsicGas < 20000, 'Oversized input did not reject cheaply');
      results.push({ name: item.name, origin: item.origin, tcId: item.tcId, expected: item.expected, shapePolicyOnly: item.shapePolicyOnly === true,
        keyBytes: item.key.length, signatureBytes: item.signature.length, messageBytes: item.message.length, contextBytes: item.context.length,
        inputSha256: { key: hash(item.key), signature: hash(item.signature), message: hash(item.message), context: hash(item.context) }, transcript: item.transcript,
        checks: { transcriptMatches: true, noble: item.shapePolicyOnly ? null : true, openssl: item.shapePolicyOnly ? null : true, minedOutputMatches: true }, calldata, ...evidence, executionGasNetOfRefunds: evidence.gasUsed - calldata.intrinsicGas });
    }
    phase = 'fixed-payload-adapter'; const adapterResults = [];
    for (const [name, signature, expected] of [['fixed-context valid', fixedSignature, true], ['wrong-context signature', maxContextSignature, false]]) {
      assert.equal(slh.verify(signature, payload, pair.publicKey, { context: DIGEST_CONTEXT }), expected);
      await checkNative({ ...fixture, name, signature, expected });
      const data = iface.encodeFunctionData('verifyDigest', [hexlify(pair.publicKey), hexlify(signature), hexlify(payload)]), { evidence } = await mined(address, data);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed)); assert.equal(iface.decodeFunctionResult('verifyDigest', trace.output)[0], expected);
      adapterResults.push({ name, expected, checks: { noble: true, openssl: true, minedOutputMatches: true }, ...evidence, calldata: calldataCost(data) });
    }
    phase = 'fixed-lower-gas-comparisons';
    const gasComparisons = [];
    const hasExhaustion = trace => /out of gas/i.test(trace.error ?? '') || (trace.calls ?? []).some(hasExhaustion);
    for (const [name, cap] of [['existing ML relay profile budget', 12000000n], ['local comparison budget', 30000000n]]) {
      const data = iface.encodeFunctionData('verifyDigest', [hexlify(pair.publicKey), hexlify(fixedSignature), hexlify(payload)]);
      const { evidence } = await mined(address, data, cap, 0);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]);
      assert(trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed));
      assert(hasExhaustion(trace), 'Lower-budget failure was not attributable to gas exhaustion');
      gasComparisons.push({ name, input: 'same valid fixed-context public fixture; standalone verifyDigest only', expectedSignatureValid: true,
        outcome: 'mined gas-exhaustion failure; no verification verdict', verificationResult: null, traceError: trace.error,
        calldata: calldataCost(data), ...evidence });
    }
    phase = 'integrity'; assert.deepEqual(await record(upstream), sources); assert.equal(hash(await readFile(anvil)), anvilSha256); assert.equal(hash(await readFile(openssl)), opensslSha256); assert.equal(hash(await readFile(join(root, 'node_modules/solc/soljson.js'))), compilerBinarySha256); assert.equal(hash(await readFile(join(root, 'node_modules/@noble/post-quantum/slh-dsa.js'))), nobleSourceSha256);
    const report = {
      version: 'brainchain.local-slh-sha2-192s-verifier.v1', recordedAt: new Date().toISOString(), result: 'passed', environment: 'isolated nonforked Anvil; no public-chain broadcast',
      suite: 'SLH-DSA-SHA2-192s', parameters: { n: 24, h: 63, d: 7, hPrime: 9, a: 14, k: 17, w: 16, len1: 48, len2: 3, len: 51, m: 39, publicKeyBytes: 48, signatureBytes: 16224 },
      profile: { chainId: Number(chainId), hardfork: 'Cancun', anvilVersion: anvilVersion.stdout.trim(), anvilSha256, forked: false, blockGasLimit: Number(blockGasLimit), transactionGasLimit: Number(gasLimit), envelope: 'Deliberately enlarged local feasibility envelope; not a BrainChain network cap', gasPrice: gasPrice.toString(), calibration: calibration.evidence },
      provenance: { sources, upstream, compiler: { version: solc.version(), binarySha256: compilerBinarySha256, settings, standardInputSha256: hash(JSON.stringify(input)), warnings: result.errors?.filter(error => error.severity === 'warning').map(error => error.errorCode) ?? [] }, dependencies, nobleSourceSha256, node: process.version,
        openssl: { version: opensslVersion.stdout.trim(), binarySha256: opensslSha256, provider: 'default', configuration: 'OPENSSL_CONF=/dev/null; fixed locale' }, vectors: { sha256: hash(await readFile(join(root, 'vectors.json'))), revision: vectors.revision, sources: vectors.sources, group: vectors.group } },
      build: { creationBytes: getBytes(bytecode).length, runtimeBytes: getBytes(runtime).length, creationCodeHash: keccak256(bytecode), runtimeCodeHash: keccak256(runtime), deployment: deployed.evidence },
      publicFixture: { publicKey: hexlify(pair.publicKey), payload: hexlify(payload), context: hexlify(DIGEST_CONTEXT), signature: hexlify(fixedSignature), maxContext: hexlify(maxContext), maxContextSignature: hexlify(maxContextSignature) },
      correctness: { officialCases: 14, officialAccepted: 2, officialRejected: 12, totalGenericCases: cases.length, fixedAdapterCases: 2, fullTranscriptMatch: true, allApplicableIndependentVerifiersAgree: true, allFullEnvelopeMinedOutputsMatch: true }, results, adapterResults, gasComparisons,
      limitations: [
        'Unaudited local SHA2-192s verification prototype; not FIPS validation, a security proof, a production verifier or a selected BrainChain signature suite.',
        'The 80-million transaction and 100-million block gas limits are deliberately enlarged local test settings. Measured receipts do not establish public-chain deployability, Nitro fees, throughput or network acceptance.',
        'The separate 12-million and 30-million gas runs use a valid signature and record mined gas exhaustion, not a false cryptographic verdict. Twelve million matches the existing ML relay profile; thirty million is only a comparison budget. Neither is asserted to be a public network cap.',
        'Pure framing is applied exactly once. Generic verification bounds messages to 8192 bytes and contexts to 255 bytes. Prehash/internal interfaces and other parameter sets are unsupported.',
        'The 32-byte adapter has a fixed local-research context only. It has no account, chain, action, nonce, expiry or policy binding and cannot replace the frozen ML-DSA account verifier.',
        'Intermediate transcript agreement uses a separately written Nodecrypto implementation; final signatures also check against independent Noble and OpenSSL implementations and 14 official sample cases. This is not exhaustive conformance or audit coverage.',
        'SCL SHA512 sources and license bytes are unchanged. Its scratch-memory convention remains an upstream assumption; full transcript execution exercises repeated hashing, but does not constitute a formal memory-safety proof.',
        'Raw receipt gas includes calldata, ABI, memory and loop overhead. Only listed fresh-key and published-vector observations are measured; no worst-case gas bound is claimed.',
        'Memory high-water use is unmeasured. Repeated allocations and one-shot hashing can grow memory; fixed loop counts alone do not establish a resource bound. Prefix reuse and memory optimization are deferred.',
        'All keys used for generated signatures are ephemeral; reports contain only public keys/signatures/messages. No operator keys, public RPC, public transactions, core modifications or migration of existing accounts.',
      ],
    };
    await mkdir(dirname(output), { recursive: true }); await writeFile(output, JSON.stringify(report, null, 2) + '\n', { flag: 'wx', mode: 0o644 });
    console.log(JSON.stringify({ result: 'passed', genericCases: cases.length, adapterCases: 2, runtimeBytes: getBytes(runtime).length, maximumObservedGas: Math.max(...results.map(row => row.gasUsed), ...adapterResults.map(row => row.gasUsed)) }));
  } finally { provider?.destroy(); await stop(node); await rm(temporary, { recursive: true, force: true }); }
}
main().catch(error => { console.error(`Verifier probe stopped during ${phase}: ${error.message.replaceAll(root, '$PQ_SLH_VERIFIER/')}`); process.exitCode = 1; });
