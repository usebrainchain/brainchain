import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { lstat, mkdir, mkdtemp, readFile, readdir, readlink, realpath, rm, writeFile } from 'node:fs/promises';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { slh_dsa_sha2_192s as slh } from '@noble/post-quantum/slh-dsa.js';
import { Interface, JsonRpcProvider, Wallet, ZeroAddress, getBytes, hexlify, keccak256, parseEther, toQuantity } from 'ethers';
import solc from 'solc';
import { transcript } from '../pq-slh-verifier/transcript.mjs';

const root = fileURLToPath(new URL('./', import.meta.url));
const verifierRoot = fileURLToPath(new URL('../pq-slh-verifier/', import.meta.url));
const hash = value => createHash('sha256').update(value).digest('hex');
const referenceHash = '3bde41a228b6def502181957e885ec8dc839d738c702902f33994309c4464a2c';
const memoryHash = '59d08dd1af42283bc1482eeb36a45a64f2962b144a15e7fa0cb81ef378c372c9';
const fixtureHash = 'be7d6ccb94495b8f34c005e05555f411c412bc34f4f31b1e8a4e44ee9872a913';
const chainId = 31341n, gasLimit = 80000000n, gasPrice = 1000000000n;
const env = { PATH: '/usr/bin:/bin:/usr/sbin:/sbin', LC_ALL: 'C', OPENSSL_CONF: '/dev/null' };
const sourceNames = ['probe.mjs', 'prepare-vectors.mjs', 'package.json', 'package-lock.json', 'vectors.json'];
let phase = 'inputs';

async function files(directory, names) {
  return Promise.all(names.map(async path => {
    const bytes = await readFile(join(directory, path));
    return { path, bytes: bytes.length, sha256: hash(bytes) };
  }));
}

async function tree(directory, skip = []) {
  const records = [];
  async function visit(relative) {
    for (const entry of (await readdir(join(directory, relative), { withFileTypes: true })).sort((a, b) => a.name.localeCompare(b.name))) {
      const path = relative ? `${relative}/${entry.name}` : entry.name;
      if (!relative && skip.includes(entry.name)) continue;
      if (entry.isDirectory()) await visit(path);
      else if (entry.isSymbolicLink()) records.push({ path, link: await readlink(join(directory, path)) });
      else {
        assert(entry.isFile());
        const bytes = await readFile(join(directory, path));
        records.push({ path, bytes: bytes.length, sha256: hash(bytes) });
      }
    }
  }
  await visit('');
  return records;
}

function native(binary, args) {
  const result = spawnSync(binary, args, { env, encoding: 'utf8', timeout: 30000, maxBuffer: 1024 * 1024, stdio: ['ignore', 'pipe', 'pipe'] });
  assert(!result.error && result.signal === null, 'Native invocation failed');
  return result;
}

async function unusedPort() {
  const server = createServer();
  server.listen(0, '127.0.0.1');
  await once(server, 'listening');
  const { port } = server.address();
  await new Promise((resolve, reject) => server.close(error => error ? reject(error) : resolve()));
  return port;
}

async function stop(node) {
  if (!node?.pid || node.exitCode !== null || node.signalCode !== null) return;
  const exited = once(node, 'exit'), timer = setTimeout(() => node.kill('SIGKILL'), 2000);
  timer.unref();
  node.kill('SIGTERM');
  try { await exited; } finally { clearTimeout(timer); }
}

function calldataCost(data) {
  const bytes = getBytes(data), zeroBytes = bytes.reduce((total, byte) => total + Number(byte === 0), 0);
  return { bytes: bytes.length, zeroBytes, intrinsicGas: 21000 + zeroBytes * 4 + (bytes.length - zeroBytes) * 16 };
}

function checkTranscript(actual, expected) {
  assert.equal(actual.shapeValid, true);
  assert.equal(actual.valid, true);
  assert.equal(actual.digest, expected.digest);
  assert.equal(actual.tree.toString(), expected.tree);
  assert.equal(Number(actual.leaf), expected.leaf);
  assert.equal(actual.forsRoot, expected.forsRoot);
  assert.deepEqual([...actual.roots], expected.roots);
  assert.equal(Number(actual.chainSteps), expected.chainSteps);
}

function compile(input, source, name, expected) {
  const standardInputSha256 = hash(JSON.stringify(input));
  assert.equal(standardInputSha256, expected.compilerInputSha256, 'Pinned compiler input changed');
  const result = JSON.parse(solc.compile(JSON.stringify(input)));
  assert.equal(result.errors?.filter(error => error.severity === 'error').length ?? 0, 0, 'Compiler errors');
  const warnings = result.errors?.filter(error => error.severity === 'warning').map(error => error.errorCode) ?? [];
  assert.deepEqual(warnings, expected.warnings);
  const contract = result.contracts[source][name];
  const bytecode = '0x' + contract.evm.bytecode.object, runtime = '0x' + contract.evm.deployedBytecode.object;
  assert.equal(keccak256(bytecode), expected.creationCodeHash);
  assert.equal(keccak256(runtime), expected.runtimeCodeHash);
  assert.equal(getBytes(runtime).length, expected.runtimeBytes);
  assert.equal(getBytes(bytecode).length, expected.creationBytes);
  return { name, bytecode, runtime, iface: new Interface(contract.abi), evidence: {
    name, standardInputSha256, runtimeBytes: getBytes(runtime).length, creationBytes: getBytes(bytecode).length,
    runtimeCodeHash: keccak256(runtime), creationCodeHash: keccak256(bytecode), warnings,
  } };
}

async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: 'string' }, openssl: { type: 'string' }, out: { type: 'string', default: join(root, 'reports/coverage.json') },
  } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists; choose --out NEW_FILE'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  assert(values.anvil && values.openssl, 'Specify --anvil and --openssl executables');
  const referenceBytes = await readFile(join(verifierRoot, 'reports/verifier.json'));
  const memoryBytes = await readFile(join(verifierRoot, 'reports/memory-tmp-0.2.7.json'));
  assert.equal(hash(referenceBytes), referenceHash);
  assert.equal(hash(memoryBytes), memoryHash);
  const reference = JSON.parse(referenceBytes), memory = JSON.parse(memoryBytes);
  assert.deepEqual(await files(verifierRoot, reference.provenance.sources.map(file => file.path)), reference.provenance.sources, 'Reference sources changed');
  assert.deepEqual(await files(verifierRoot, memory.additions.map(file => file.path)), memory.additions, 'Memory experiment sources changed');
  const sources = await files(root, sourceNames), preserved = await tree(verifierRoot, ['node_modules', '.cache']);
  const dependencies = [];
  for (const expected of reference.provenance.dependencies) {
    const directory = join(root, 'node_modules', expected.package), bytes = await readFile(join(directory, 'package.json'));
    assert.equal(await realpath(directory), join(await realpath(root), 'node_modules', expected.package));
    const actual = { package: expected.package, version: JSON.parse(bytes).version, packageSha256: hash(bytes) };
    assert.deepEqual(actual, expected);
    dependencies.push(actual);
  }
  const modules = [];
  for (const specifier of ['@noble/post-quantum/slh-dsa.js', 'ethers', 'solc']) {
    const path = await realpath(fileURLToPath(import.meta.resolve(specifier))), directory = await realpath(root);
    assert(path.startsWith(join(directory, 'node_modules') + '/'), 'Loaded module is outside this package');
    modules.push({ specifier, path: path.slice(directory.length + 1), sha256: hash(await readFile(path)) });
  }
  assert.equal(modules[0].sha256, reference.provenance.nobleSourceSha256);
  const tmpBytes = await readFile(join(root, 'node_modules/tmp/package.json'));
  assert.equal(JSON.parse(tmpBytes).version, '0.2.7');
  assert.equal(hash(tmpBytes), '58dddc0fa17fbd6f4329189ffcd66d7c4a6c0487896accaf4e9853ba7462df2c');
  const inventory = await tree(join(root, 'node_modules'));
  const anvil = await realpath(values.anvil), openssl = await realpath(values.openssl);
  assert.equal(hash(await readFile(anvil)), reference.profile.anvilSha256, 'Use the calibrated Anvil 1.5.1 binary');
  assert.equal(hash(await readFile(openssl)), reference.provenance.openssl.binarySha256, 'Native verifier differs from the retained profile');
  assert.equal(solc.version(), reference.provenance.compiler.version);
  assert.equal(hash(await readFile(join(root, 'node_modules/solc/soljson.js'))), reference.provenance.compiler.binarySha256);
  const fixtureBytes = await readFile(join(root, 'vectors.json'));
  assert.equal(hash(fixtureBytes), fixtureHash, 'Extracted public corpus changed');
  const fixture = JSON.parse(fixtureBytes);
  assert.equal(fixture.version, 1);
  assert.equal(fixture.suite, 'SLH-DSA-SHA2-192s');
  assert.equal(fixture.revision, 'c719d09ba78c58c8a2083f0967c23fafb2e088bc');
  assert.equal(fixture.signatureInterface, 'external');
  assert.equal(fixture.preHash, 'pure');
  assert.deepEqual(fixture.cases.map(item => item.tcId), [...Array.from({ length: 7 }, (_, index) => 176 + index), ...Array.from({ length: 7 }, (_, index) => 488 + index)]);
  const cases = fixture.cases.map(item => ({ ...item, key: Buffer.from(item.pk, 'hex'), signature: Buffer.from(item.signature, 'hex'), message: Buffer.from(item.message, 'hex'), context: Buffer.from(item.context, 'hex') }));
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-slh-coverage-'));
  let node, provider;
  try {
    phase = 'independent-verification';
    for (const item of cases) {
      assert.equal(item.expected, true);
      assert.equal(item.key.length, 48);
      assert.equal(item.signature.length, 16224);
      item.transcript = transcript(item.key, item.signature, item.message, item.context);
      assert(item.transcript.shapeValid && item.transcript.valid, `Case ${item.tcId}: Nodecrypto transcript`);
      assert.equal(slh.verify(item.signature, item.message, item.key, { context: item.context }), true, `Case ${item.tcId}: Noble`);
      await writeFile(join(temporary, 'public.der'), Buffer.concat([Buffer.from('3040300b0609608648016503040316033100', 'hex'), item.key]));
      await writeFile(join(temporary, 'signature.bin'), item.signature);
      await writeFile(join(temporary, 'message.bin'), item.message);
      const result = native(openssl, ['pkeyutl', '-verify', '-provider', 'default', '-pubin', '-keyform', 'DER', '-inkey', join(temporary, 'public.der'), '-rawin', '-in', join(temporary, 'message.bin'), '-sigfile', join(temporary, 'signature.bin'), '-pkeyopt', `hexcontext-string:${item.context.toString('hex')}`]);
      const text = result.stdout + result.stderr;
      assert(result.status === 0 && text.includes('Signature Verified Successfully') && !text.includes('Signature Verification Failure'), `Case ${item.tcId}: OpenSSL`);
    }
    phase = 'compilation';
    const baseSources = Object.fromEntries(await Promise.all(reference.provenance.sources.filter(file => file.path.endsWith('.sol')).map(async file => [file.path, { content: await readFile(join(verifierRoot, file.path), 'utf8') }])));
    const baseInput = { language: 'Solidity', sources: baseSources, settings: reference.provenance.compiler.settings };
    const extraSources = Object.fromEntries(await Promise.all(memory.additions.filter(file => file.path.endsWith('.sol')).map(async file => [file.path, { content: await readFile(join(verifierRoot, file.path), 'utf8') }])));
    const memoryInput = { language: 'Solidity', sources: { ...baseSources, ...extraSources }, settings: memory.compiler.variantSettings };
    const baseline = compile(baseInput, 'src/SlhDsaSha2192s.sol', 'SlhDsaSha2192s', memory.builds[0]);
    const variant = compile(memoryInput, 'src/SlhDsaSha2192sMemory.sol', 'SlhDsaSha2192sMemory', memory.builds[1]);
    assert.equal(baseline.evidence.standardInputSha256, reference.provenance.compiler.standardInputSha256);
    phase = 'isolated-local-node';
    const port = await unusedPort(), endpoint = `http://127.0.0.1:${port}`;
    node = spawn(anvil, ['--host', '127.0.0.1', '--port', String(port), '--chain-id', String(chainId), '--hardfork', 'cancun', '--gas-limit', '100000000', '--base-fee', String(gasPrice), '--gas-price', String(gasPrice), '--no-priority-fee', '--accounts', '0', '--silent'], { cwd: temporary, env, stdio: ['ignore', 'ignore', 'ignore'] });
    let spawnError, ready = false;
    node.on('error', error => { spawnError = error; });
    for (let attempt = 0; attempt < 100; attempt++) {
      if (spawnError) throw spawnError;
      assert.equal(node.exitCode, null, 'Anvil exited');
      try {
        const response = await fetch(endpoint, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'eth_chainId', params: [] }), signal: AbortSignal.timeout(500) });
        assert.equal(BigInt((await response.json()).result), chainId);
        ready = true;
        break;
      } catch (error) { if (error.code === 'ERR_ASSERTION') throw error; await delay(100); }
    }
    assert(ready, 'Local node did not start');
    provider = new JsonRpcProvider(endpoint, undefined, { batchMaxCount: 1, cacheTimeout: -1 });
    provider.pollingInterval = 50;
    const nodeInfo = await provider.send('anvil_nodeInfo', []);
    assert.equal(nodeInfo.hardFork, 'Cancun');
    assert.equal(nodeInfo.environment.chainId, Number(chainId));
    assert.equal(nodeInfo.forkConfig.forkUrl, null);
    const wallet = Wallet.createRandom().connect(provider);
    await provider.send('anvil_setBalance', [wallet.address, toQuantity(parseEther('100'))]);
    async function mined(to, data, cap = gasLimit) {
      assert.equal(BigInt(await provider.send('eth_chainId', [])), chainId);
      const nonce = Number(BigInt(await provider.send('eth_getTransactionCount', [wallet.address, 'pending'])));
      const transaction = await wallet.sendTransaction({ chainId, type: 0, gasPrice, gasLimit: cap, nonce, to, data, value: 0n });
      for (let attempt = 0; attempt < 200; attempt++) {
        const receipt = await provider.send('eth_getTransactionReceipt', [transaction.hash]);
        if (!receipt) { await delay(50); continue; }
        assert.equal(Number(BigInt(receipt.status)), 1, 'Local transaction failed');
        assert(BigInt(receipt.gasUsed) <= cap);
        assert.equal((await provider.send('eth_getBlockByNumber', [receipt.blockNumber, false])).hash, receipt.blockHash);
        const saved = await provider.send('eth_getTransactionByHash', [transaction.hash]);
        assert.equal(saved.input, data.toLowerCase());
        assert.equal(saved.from.toLowerCase(), wallet.address.toLowerCase());
        assert.equal(BigInt(saved.chainId), chainId);
        assert.equal(BigInt(saved.gas), cap);
        assert.equal(BigInt(saved.value), 0n);
        return { receipt, evidence: { transactionHash: transaction.hash, blockHash: receipt.blockHash, blockNumber: Number(BigInt(receipt.blockNumber)), gasUsed: Number(BigInt(receipt.gasUsed)), signedGasLimit: Number(cap), status: 1 } };
      }
      throw new Error('Local receipt timeout');
    }
    phase = 'calibration';
    const calibration = await mined(ZeroAddress, '0x' + 'ab'.repeat(1024), 100000n);
    assert.equal(calibration.evidence.gasUsed, 37384);
    phase = 'deployment';
    for (const contract of [baseline, variant]) {
      const deployed = await mined(null, contract.bytecode, 10000000n);
      contract.address = deployed.receipt.contractAddress;
      assert.equal(await provider.send('eth_getCode', [contract.address, 'latest']), contract.runtime);
      contract.evidence.deployment = deployed.evidence;
    }
    phase = 'paired-transcripts-and-mining';
    const results = [];
    for (const item of cases) {
      const args = [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)];
      const row = { tgId: item.tgId, tcId: item.tcId, deterministic: item.deterministic, expected: true,
        keyBytes: item.key.length, signatureBytes: item.signature.length, messageBytes: item.message.length, contextBytes: item.context.length,
        inputSha256: Object.fromEntries(['key', 'signature', 'message', 'context'].map(field => [field, hash(item[field])])),
        transcript: item.transcript, checks: { noble: true, openssl: true, referenceTranscript: true, memoryTranscript: true, referenceMinedVerdict: true, memoryMinedVerdict: true } };
      let previousData;
      for (const [name, contract] of [['reference', baseline], ['memory', variant]]) {
        const transcriptData = contract.iface.encodeFunctionData('transcript', args);
        const response = await provider.send('eth_call', [{ to: contract.address, data: transcriptData, gas: toQuantity(gasLimit) }, 'latest']);
        checkTranscript(contract.iface.decodeFunctionResult('transcript', response)[0], item.transcript);
        const data = contract.iface.encodeFunctionData('verifyPure', args);
        if (previousData) assert.equal(data, previousData, 'Paired calldata differs');
        previousData = data;
        const { evidence } = await mined(contract.address, data);
        const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]);
        assert(!trace.error, 'Mined verification trace failed');
        assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed));
        assert.equal(contract.iface.decodeFunctionResult('verifyPure', trace.output)[0], true);
        const calldata = calldataCost(data);
        row[name] = { ...evidence, verificationResult: true, output: trace.output, transcriptOutputSha256: hash(getBytes(response)),
          calldata, calldataSha256: hash(getBytes(data)), executionGasNetOfRefunds: evidence.gasUsed - calldata.intrinsicGas };
      }
      row.gasSaved = row.reference.gasUsed - row.memory.gasUsed;
      row.percentageSaved = row.gasSaved / row.reference.gasUsed * 100;
      results.push(row);
      console.log(JSON.stringify({ tcId: item.tcId, referenceGas: row.reference.gasUsed, memoryGas: row.memory.gasUsed }));
    }
    phase = 'integrity';
    assert.deepEqual(await files(root, sourceNames), sources, 'Coverage source changed during run');
    assert.deepEqual(await tree(verifierRoot, ['node_modules', '.cache']), preserved, 'Existing verifier files changed during run');
    assert.deepEqual(await tree(join(root, 'node_modules')), inventory, 'Installed dependencies changed during run');
    assert.equal(hash(await readFile(anvil)), reference.profile.anvilSha256);
    assert.equal(hash(await readFile(openssl)), reference.provenance.openssl.binarySha256);
    for (const contract of [baseline, variant]) assert.equal(await provider.send('eth_getCode', [contract.address, 'latest']), contract.runtime);
    const report = {
      version: 'brainchain.local-slh-sha2-192s-valid-coverage.v1', recordedAt: new Date().toISOString(), result: 'passed',
      environment: 'isolated nonforked Anvil; no public-chain broadcast',
      input: { fixture: 'vectors.json', fixtureSha256: fixtureHash, bytes: fixtureBytes.length, revision: fixture.revision, suite: fixture.suite,
        signatureInterface: fixture.signatureInterface, preHash: fixture.preHash, sources: fixture.sources, groups: fixture.groups,
        extraction: 'Public key, message, context and expected signature from pinned official sigGen samples; no private test key, seed or signing randomness retained' },
      reference: { report: '../pq-slh-verifier/reports/verifier.json', sha256: referenceHash, memoryReport: '../pq-slh-verifier/reports/memory-tmp-0.2.7.json', memorySha256: memoryHash,
        preservedFiles: preserved, allExistingVerifierFilesUnchanged: true },
      provenance: { sources, dependencies, loadedModules: modules, installedTmp: { version: '0.2.7', packageSha256: hash(tmpBytes) },
        installedFileInventory: { entries: inventory.length, sha256: hash(JSON.stringify(inventory)) }, node: process.version,
        compiler: { version: solc.version(), binarySha256: reference.provenance.compiler.binarySha256, referenceSettings: baseInput.settings, memorySettings: memoryInput.settings },
        nobleSourceSha256: modules[0].sha256, openssl: reference.provenance.openssl, transcript: '../pq-slh-verifier/transcript.mjs' },
      profile: { chainId: Number(chainId), hardfork: 'Cancun', anvilVersion: reference.profile.anvilVersion, anvilSha256: reference.profile.anvilSha256,
        forked: false, blockGasLimit: 100000000, transactionGasLimit: Number(gasLimit), enlargedLocalEnvelope: true, gasPrice: gasPrice.toString(), calibration: calibration.evidence },
      builds: [baseline.evidence, variant.evidence],
      correctness: { officialValidCases: 14, deterministicCases: 7, hedgedCases: 7, nobleAccepted: 14, opensslAccepted: 14, nodecryptoAccepted: 14,
        fullEvmTranscriptsMatch: 28, minedReferenceAccepted: 14, minedMemoryAccepted: 14, identicalPairedCalldata: true },
      results,
      limitations: [
        'These selected external Pure sigGen samples broaden valid-signature coverage. They are not exhaustive conformance validation, NIST certification, a cryptographic audit or proof of memory safety.',
        'This package adds no malformed-input or adversarial tests. It does not generate SLH keys or signatures, test production entropy, or exercise the fixed-context adapter.',
        'Preparation checks the full immutable source corpora; this probe checks the exact extracted public fixture digest. The ignored full corpora contain publicly supplied NIST test keys and randomness, which are excluded from this fixture and report.',
        'The enlarged 80M transaction and 100M block limits are local settings, not public network limits. Actual receipt gas for these inputs is not a worst-case bound or Nitro fee forecast.',
        'The existing reference and memory contracts, compiler settings and bytecode remain unchanged. No account integration, public deployment or suite selection is established.',
        'Executable and module hashes identify these files; they do not audit shared native libraries, the operating system or dependency implementations.',
      ],
    };
    await mkdir(dirname(output), { recursive: true });
    await writeFile(output, JSON.stringify(report, null, 2) + '\n', { flag: 'wx', mode: 0o644 });
    console.log(JSON.stringify({ result: 'passed', officialValidCases: results.length, minedVerifications: results.length * 2 }));
  } finally { provider?.destroy(); await stop(node); await rm(temporary, { recursive: true, force: true }); }
}

main().catch(error => { console.error(`Coverage probe stopped during ${phase}: ${error.message.replaceAll(root, '$PQ_SLH_COVERAGE/').replaceAll(verifierRoot, '$PQ_SLH_VERIFIER/')}`); process.exitCode = 1; });
