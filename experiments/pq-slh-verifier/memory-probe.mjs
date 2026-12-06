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
import { AbiCoder, Interface, JsonRpcProvider, Wallet, ZeroAddress, getBytes, hexlify, keccak256, parseEther, toQuantity } from 'ethers';
import solc from 'solc';
import { address as adrs, transcript } from './transcript.mjs';
import { retainedCases } from './memory-fixtures.mjs';

const root = fileURLToPath(new URL('./', import.meta.url));
const referenceHash = '3bde41a228b6def502181957e885ec8dc839d738c702902f33994309c4464a2c';
const hash = value => createHash('sha256').update(value).digest('hex');
const chainId = 31340n, gasPrice = 1000000000n, gasLimit = 80000000n;
const env = { PATH: '/usr/bin:/bin:/usr/sbin:/sbin', LC_ALL: 'C', OPENSSL_CONF: '/dev/null' };
const additions = ['memory-probe.mjs', 'memory-fixtures.mjs', 'src/SlhDsaSha2192sMemory.sol', 'src/MemoryComposition.sol'];
const preservedExtras = [
  { path: '.gitignore', bytes: 22, sha256: 'af4ab05e427b8408f81adcadfbc042fc81f69e62cc750bece8b8bde1152886ee' },
  { path: 'README.md', bytes: 5766, sha256: '422318e6729c03b004f5b1f180dd9a98211f40e43492ee24dafb229a26fa19a2' },
  { path: 'REVIEW.md', bytes: 3469, sha256: 'c0940c00304b2a7d3021b50183d5b8bff6d46d96c3197d88e0383eea19a78d5a' },
  { path: 'reports/verifier.json', bytes: 142265, sha256: referenceHash },
];
const patchedManifests = [
  { path: 'package.json', bytes: 459, sha256: '17a4c4dc63eb412f78ffa4d65e332f26247b769b2ffbfd19f4eab55554ce595b' },
  { path: 'package-lock.json', bytes: 9307, sha256: 'a13b13d551b30e6bb26fc0527aa77b37ea565b6e9c03ebcd9051b7bafbf2d3eb' },
];
const tmpProfiles = {
  historical: { version: '0.0.33', packageSha256: '0d16aba4ccec87190ee9759b70afcb3e57f068f311d440b5093bde3a4c7a8175' },
  'tmp-0.2.7': { version: '0.2.7', packageSha256: '58dddc0fa17fbd6f4329189ffcd66d7c4a6c0487896accaf4e9853ba7462df2c' },
};
let phase = 'inputs';
async function files(paths) { return Promise.all(paths.map(async path => { const bytes = await readFile(join(root, path)); return { path, bytes: bytes.length, sha256: hash(bytes) }; })); }
async function dependencyInventory(directory = 'node_modules') {
  const records = [];
  async function visit(path) {
    for (const item of (await readdir(join(root, path), { withFileTypes: true })).sort((a, b) => a.name.localeCompare(b.name))) {
      const target = `${path}/${item.name}`;
      if (item.isDirectory()) await visit(target);
      else if (item.isSymbolicLink()) records.push({ path: target, link: await readlink(join(root, target)) });
      else { assert(item.isFile()); const bytes = await readFile(join(root, target)); records.push({ path: target, bytes: bytes.length, sha256: hash(bytes) }); }
    }
  }
  await visit(directory); return { entries: records.length, sha256: hash(JSON.stringify(records)) };
}
function native(binary, args) { const result = spawnSync(binary, args, { env, encoding: 'utf8', timeout: 30000, maxBuffer: 1024 * 1024, stdio: ['ignore', 'pipe', 'pipe'] }); assert(!result.error && result.signal === null); return result; }
async function unusedPort() { const server = createServer(); server.listen(0, '127.0.0.1'); await once(server, 'listening'); const { port } = server.address(); await new Promise((resolve, reject) => server.close(error => error ? reject(error) : resolve())); return port; }
async function stop(node) { if (!node?.pid || node.exitCode !== null || node.signalCode !== null) return; const exited = once(node, 'exit'), timer = setTimeout(() => node.kill('SIGKILL'), 2000); timer.unref(); node.kill('SIGTERM'); try { await exited; } finally { clearTimeout(timer); } }
function cost(data) { const bytes = getBytes(data), zeros = bytes.reduce((sum, byte) => sum + Number(byte === 0), 0); return { bytes: bytes.length, intrinsicGas: 21000 + zeros * 4 + (bytes.length - zeros) * 16 }; }
function checkTranscript(actual, expected) {
  assert.equal(actual.shapeValid, expected.shapeValid); assert.equal(actual.valid, expected.valid); if (!expected.shapeValid) return;
  assert.equal(actual.digest, expected.digest); assert.equal(actual.tree.toString(), expected.tree); assert.equal(Number(actual.leaf), expected.leaf); assert.equal(actual.forsRoot, expected.forsRoot); assert.deepEqual([...actual.roots], expected.roots); assert.equal(Number(actual.chainSteps), expected.chainSteps);
}
function compositionOracle(input) {
  const sha = (algorithm, ...parts) => createHash(algorithm).update(Buffer.concat(parts)).digest().subarray(0, 24);
  const seed = Buffer.from('0102030405060708090a0b0c0d0e0f101112131415161718', 'hex'), tree = 0x123456789abcdn;
  const prefix = Buffer.concat([seed, Buffer.alloc(104)]);
  const first = sha('sha512', prefix, adrs(3, tree, 4, 511), input);
  const pair = sha('sha512', prefix, adrs(3, tree, 2, 0, 9, 1), first, seed);
  const chain = sha('sha256', seed, Buffer.alloc(40), adrs(3, tree, 0, 511, 50, 14), pair);
  const zeroInput = sha('sha512', prefix, adrs(3, tree, 4, 511), Buffer.alloc(64));
  const coder = AbiCoder.defaultAbiCoder(), sentinel = coder.encode(['bytes', 'uint256'], [hexlify(input), 0x123456789n]);
  const live = keccak256(coder.encode(['bytes', 'bytes', 'bytes', 'bytes'], [hexlify(input), sentinel, hexlify(Buffer.alloc(408, 0xa7)), hexlify(Buffer.alloc(1224, 0x3c))]));
  return { first: hexlify(first), pair: hexlify(pair), chain: hexlify(chain), zeroInput: hexlify(zeroInput), live, zeroHash: keccak256(Buffer.alloc(64)) };
}
async function main() {
  const { values } = parseArgs({ options: { profile: { type: 'string', default: 'historical' }, anvil: { type: 'string', default: '/tmp/brainchain-anvil-1.5.1/anvil' }, openssl: { type: 'string', default: '/opt/homebrew/opt/openssl@3/bin/openssl' }, out: { type: 'string', default: join(root, 'reports/memory.json') } } });
  assert(Object.hasOwn(tmpProfiles, values.profile), 'Profile must be historical or tmp-0.2.7');
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists; choose --out NEW_FILE'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  const bytes = await readFile(join(root, 'reports/verifier.json')); assert.equal(hash(bytes), referenceHash);
  const reference = JSON.parse(bytes);
  const historicalFiles = [...reference.provenance.sources, ...preservedExtras].sort((a, b) => a.path.localeCompare(b.path));
  const originalPaths = historicalFiles.map(file => file.path);
  const originals = await files(originalPaths);
  const profileSources = values.profile === 'tmp-0.2.7' ? patchedManifests.map(file => ({ ...file, path: `profiles/tmp-0.2.7/${file.path}` })) : [];
  assert.deepEqual(await files(profileSources.map(file => file.path)), profileSources, 'Approved profile manifest changed');
  const manifestChanges = [];
  for (const file of historicalFiles) {
    const approved = values.profile === 'tmp-0.2.7' && patchedManifests.find(item => item.path === file.path);
    const actual = originals.find(current => current.path === file.path);
    assert.deepEqual(actual, approved || file, 'Reviewed source or selected manifest changed');
    if (approved) manifestChanges.push({ path: file.path, historical: file, selected: actual, profileSource: `profiles/tmp-0.2.7/${file.path}` });
  }
  const loadedDependencies = [];
  for (const dependency of reference.provenance.dependencies) {
    const path = `node_modules/${dependency.package}/package.json`, bytes = await readFile(join(root, path));
    assert.equal(await realpath(join(root, `node_modules/${dependency.package}`)), join(await realpath(root), `node_modules/${dependency.package}`), 'Dependency must be installed inside this package');
    const actual = { package: dependency.package, version: JSON.parse(bytes).version, packageSha256: hash(bytes) };
    assert.deepEqual(actual, dependency, 'Cryptographic or compiler dependency changed'); loadedDependencies.push(actual);
  }
  const loadedModules = [];
  for (const specifier of ['@noble/post-quantum/slh-dsa.js', 'ethers', 'solc']) {
    const absolute = await realpath(fileURLToPath(import.meta.resolve(specifier))), directory = await realpath(root);
    assert(absolute.startsWith(join(directory, 'node_modules') + '/'), 'Loaded module must resolve inside this package');
    loadedModules.push({ specifier, path: absolute.slice(directory.length + 1), sha256: hash(await readFile(absolute)) });
  }
  assert.equal(loadedModules[0].sha256, reference.provenance.nobleSourceSha256, 'Noble verification module changed');
  const tmpBytes = await readFile(join(root, 'node_modules/tmp/package.json'));
  const installedTmp = { version: JSON.parse(tmpBytes).version, packageSha256: hash(tmpBytes) };
  assert.deepEqual(installedTmp, tmpProfiles[values.profile], 'Installed tmp does not match selected profile');
  const depsBefore = await dependencyInventory(), addedSources = await files(additions);
  const anvil = await realpath(values.anvil), openssl = await realpath(values.openssl);
  assert.equal(hash(await readFile(anvil)), reference.profile.anvilSha256, 'Use the same calibrated Anvil binary for this comparison');
  assert.equal(hash(await readFile(openssl)), reference.provenance.openssl.binarySha256, 'Use the same native verifier binary');
  assert.equal(solc.version(), reference.provenance.compiler.version);
  assert.equal(hash(await readFile(join(root, 'node_modules/solc/soljson.js'))), reference.provenance.compiler.binarySha256);
  const vectors = JSON.parse(await readFile(join(root, 'vectors.json'))), fixtures = retainedCases(reference, vectors);
  for (const item of fixtures.cases) { assert.deepEqual(transcript(item.key, item.signature, item.message, item.context), item.row.transcript); if (!item.row.shapePolicyOnly) assert.equal(slh.verify(item.signature, item.message, item.key, { context: item.context }), item.row.expected); }
  for (const item of fixtures.adapters) assert.equal(slh.verify(item.signature, item.message, item.key, { context: item.context }), item.row.expected);
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-slh-memory-'));
  let node, provider;
  try {
    phase = 'independent-oracles';
    for (const item of [...fixtures.cases.filter(item => !item.row.shapePolicyOnly), ...fixtures.adapters]) {
      await writeFile(join(temporary, 'public.der'), Buffer.concat([Buffer.from('3040300b0609608648016503040316033100', 'hex'), item.key]));
      await writeFile(join(temporary, 'signature.bin'), item.signature); await writeFile(join(temporary, 'message.bin'), item.message);
      const result = native(openssl, ['pkeyutl', '-verify', '-provider', 'default', '-pubin', '-keyform', 'DER', '-inkey', join(temporary, 'public.der'), '-rawin', '-in', join(temporary, 'message.bin'), '-sigfile', join(temporary, 'signature.bin'), '-pkeyopt', `hexcontext-string:${item.context.toString('hex')}`]);
      const text = result.stdout + result.stderr;
      const accepted = result.status === 0 && text.includes('Signature Verified Successfully') && !text.includes('Signature Verification Failure');
      const rejected = result.status === 1 && text.includes('Signature Verification Failure') && !text.includes('Signature Verified Successfully');
      assert(accepted || rejected); assert.equal(accepted, item.row.expected);
    }
    phase = 'compilation';
    const baseSources = Object.fromEntries(await Promise.all(reference.provenance.sources.filter(file => file.path.endsWith('.sol')).map(async file => [file.path, { content: await readFile(join(root, file.path), 'utf8') }])));
    const baseInput = { language: 'Solidity', sources: baseSources, settings: reference.provenance.compiler.settings };
    assert.equal(hash(JSON.stringify(baseInput)), reference.provenance.compiler.standardInputSha256, 'Reference compiler input differs');
    function compile(input, source, name) {
      const output = JSON.parse(solc.compile(JSON.stringify(input))); assert.equal(output.errors?.filter(error => error.severity === 'error').length ?? 0, 0);
      const contract = output.contracts[source][name], bytecode = '0x' + contract.evm.bytecode.object, runtime = '0x' + contract.evm.deployedBytecode.object;
      assert(getBytes(bytecode).length <= 49152 && getBytes(runtime).length <= 24576);
      return { name, bytecode, runtime, iface: new Interface(contract.abi), compilerInputSha256: hash(JSON.stringify(input)), warnings: output.errors?.filter(error => error.severity === 'warning').map(error => error.errorCode) ?? [] };
    }
    const baseline = compile(baseInput, 'src/SlhDsaSha2192s.sol', 'SlhDsaSha2192s');
    assert.equal(keccak256(baseline.runtime), reference.build.runtimeCodeHash); assert.equal(keccak256(baseline.bytecode), reference.build.creationCodeHash);
    const extraSources = Object.fromEntries(await Promise.all(additions.filter(path => path.endsWith('.sol')).map(async path => [path, { content: await readFile(join(root, path), 'utf8') }])));
    const variantSettings = structuredClone(reference.provenance.compiler.settings);
    variantSettings.outputSelection = { 'src/SlhDsaSha2192sMemory.sol': { SlhDsaSha2192sMemory: ['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object'] }, 'src/MemoryComposition.sol': { MemoryComposition: ['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object'] } };
    const variantInput = { language: 'Solidity', sources: { ...baseSources, ...extraSources }, settings: variantSettings };
    const variant = compile(variantInput, 'src/SlhDsaSha2192sMemory.sol', 'SlhDsaSha2192sMemory'), composition = compile(variantInput, 'src/MemoryComposition.sol', 'MemoryComposition');
    phase = 'isolated-local-node';
    const port = await unusedPort(), endpoint = `http://127.0.0.1:${port}`;
    node = spawn(anvil, ['--host', '127.0.0.1', '--port', String(port), '--chain-id', String(chainId), '--hardfork', 'cancun', '--gas-limit', '100000000', '--base-fee', String(gasPrice), '--gas-price', String(gasPrice), '--no-priority-fee', '--accounts', '0', '--silent'], { cwd: temporary, env, stdio: ['ignore', 'ignore', 'ignore'] });
    let spawnError, ready = false; node.on('error', error => { spawnError = error; });
    for (let attempt = 0; attempt < 100; attempt++) {
      if (spawnError) throw spawnError; assert.equal(node.exitCode, null);
      try { const reply = await fetch(endpoint, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'eth_chainId', params: [] }), signal: AbortSignal.timeout(500) }); const json = await reply.json(); assert.equal(BigInt(json.result), chainId); ready = true; break; }
      catch (error) { if (error.code === 'ERR_ASSERTION') throw error; await delay(100); }
    }
    assert(ready); provider = new JsonRpcProvider(endpoint, undefined, { batchMaxCount: 1, cacheTimeout: -1 }); provider.pollingInterval = 50;
    const nodeInfo = await provider.send('anvil_nodeInfo', []); assert.equal(nodeInfo.hardFork, 'Cancun'); assert.equal(nodeInfo.environment.chainId, Number(chainId)); assert.equal(nodeInfo.forkConfig.forkUrl, null);
    const wallet = Wallet.createRandom().connect(provider); await provider.send('anvil_setBalance', [wallet.address, toQuantity(parseEther('100'))]);
    async function mined(to, data, cap = gasLimit) {
      assert.equal(BigInt(await provider.send('eth_chainId', [])), chainId);
      const nonce = Number(BigInt(await provider.send('eth_getTransactionCount', [wallet.address, 'pending'])));
      const tx = await wallet.sendTransaction({ chainId, type: 0, gasPrice, gasLimit: cap, nonce, to, data, value: 0n });
      for (let attempt = 0; attempt < 200; attempt++) {
        const receipt = await provider.send('eth_getTransactionReceipt', [tx.hash]); if (!receipt) { await delay(50); continue; }
        assert.equal(receipt.status, '0x1'); assert(BigInt(receipt.gasUsed) <= cap); assert.equal((await provider.send('eth_getBlockByNumber', [receipt.blockNumber, false])).hash, receipt.blockHash);
        const transaction = await provider.send('eth_getTransactionByHash', [tx.hash]); assert.equal(transaction.input, data.toLowerCase()); assert.equal(BigInt(transaction.gas), cap);
        return { receipt, evidence: { transactionHash: tx.hash, blockHash: receipt.blockHash, blockNumber: Number(BigInt(receipt.blockNumber)), gasUsed: Number(BigInt(receipt.gasUsed)), signedGasLimit: Number(cap), status: 1 } };
      }
      throw new Error('Local receipt timeout');
    }
    const calibration = await mined(ZeroAddress, '0x' + 'ab'.repeat(1024), 100000n); assert.equal(calibration.evidence.gasUsed, 37384);
    const builds = [];
    for (const contract of [baseline, variant, composition]) {
      const deployment = await mined(null, contract.bytecode, 10000000n); contract.address = deployment.receipt.contractAddress;
      assert.equal(await provider.send('eth_getCode', [contract.address, 'latest']), contract.runtime);
      builds.push({ name: contract.name, runtimeBytes: getBytes(contract.runtime).length, creationBytes: getBytes(contract.bytecode).length, runtimeCodeHash: keccak256(contract.runtime), creationCodeHash: keccak256(contract.bytecode), compilerInputSha256: contract.compilerInputSha256, warnings: contract.warnings, deployment: deployment.evidence });
    }
    phase = 'composition-memory-lifetimes'; const compositions = [];
    for (const length of [0, 1, 23, 24, 25, 31, 32, 33, 48, 63, 64, 65, 127, 128, 129, 407, 408, 409, 1223, 1224]) {
      const input = Buffer.from(Array.from({ length }, (_, i) => i % 251)), expected = compositionOracle(input);
      const data = composition.iface.encodeFunctionData('composition', [hexlify(input)]), { evidence } = await mined(composition.address, data, 5000000n);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed));
      const result = composition.iface.decodeFunctionResult('composition', trace.output)[0];
      for (const key of ['first', 'pair', 'chain', 'zeroInput', 'zeroHash']) assert.equal(result[key], expected[key], `Composition ${length}: ${key}`);
      assert.equal(result.liveBefore, expected.live); assert.equal(result.liveAfter, expected.live); assert.equal(result.finalPointer - result.checkpoint, 96n);
      compositions.push({ inputBytes: length, inputSha256: hash(input), dirtyPadding: length % 32 !== 0, expected,
        checks: { allDigestOraclesMatch: true, liveMemoryUnchanged: true, zeroSlotPreserved: true, allocatorRestoredPerHelper: true, newlyAllocatedZeroBytesCorrect: true },
        checkpoint: result.checkpoint.toString(), finalPointer: result.finalPointer.toString(), ...evidence });
    }
    phase = 'paired-transcript-gate';
    for (const item of fixtures.cases) {
      for (const contract of [baseline, variant]) {
        const data = contract.iface.encodeFunctionData('transcript', [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)]);
        const output = await provider.send('eth_call', [{ to: contract.address, data, gas: toQuantity(gasLimit) }, 'latest']); checkTranscript(contract.iface.decodeFunctionResult('transcript', output)[0], item.row.transcript);
      }
    }
    console.log(JSON.stringify({ compositionCases: compositions.length, pairedTranscriptCases: fixtures.cases.length, result: 'passed' }));
    phase = 'paired-mined-gas'; const results = [];
    for (const [method, cases] of [['verifyPure', fixtures.cases], ['verifyDigest', fixtures.adapters]]) {
      for (const item of cases) {
        const args = method === 'verifyPure' ? [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)] : [hexlify(item.key), hexlify(item.signature), hexlify(item.message)];
        const pair = {};
        for (const [label, contract] of [['reference', baseline], ['variant', variant]]) {
          const data = contract.iface.encodeFunctionData(method, args), { evidence } = await mined(contract.address, data);
          const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed)); assert.equal(contract.iface.decodeFunctionResult(method, trace.output)[0], item.row.expected);
          const calldata = cost(data); if (item.row.name.startsWith('128 KiB')) assert(evidence.gasUsed - calldata.intrinsicGas < 20000);
          pair[label] = { ...evidence, calldata, executionGasNetOfRefunds: evidence.gasUsed - calldata.intrinsicGas };
        }
        assert.equal(pair.reference.gasUsed, item.row.gasUsed, 'Reference gas changed despite identical fixture and runtime');
        const saved = pair.reference.gasUsed - pair.variant.gasUsed;
        results.push({ name: item.row.name, method, expected: item.row.expected, inputSha256: Object.fromEntries(['key', 'signature', 'message', 'context'].map(field => [field, hash(item[field])])),
          reference: pair.reference, variant: pair.variant, gasSaved: saved, percentageSaved: saved * 100 / pair.reference.gasUsed });
      }
    }
    phase = 'preservation-checks'; assert.deepEqual(await files(originalPaths), originals, 'Existing package file changed'); assert.deepEqual(await files(profileSources.map(file => file.path)), profileSources); assert.deepEqual(await dependencyInventory(), depsBefore, 'Existing dependency bytes or links changed'); assert.deepEqual(await files(additions), addedSources);
    assert.equal(hash(await readFile(anvil)), reference.profile.anvilSha256); assert.equal(hash(await readFile(openssl)), reference.provenance.openssl.binarySha256);
    const fixed = results.find(item => item.method === 'verifyDigest' && item.expected);
    const report = {
      version: 'brainchain.local-slh-sha2-192s-memory.v1', recordedAt: new Date().toISOString(), result: 'passed', environment: 'isolated nonforked Anvil; no public-chain broadcast',
      reference: { report: 'reports/verifier.json', sha256: referenceHash, runtimeCodeHash: reference.build.runtimeCodeHash, historicalFiles, preservedHistoricalFiles: originals.filter(file => !manifestChanges.some(change => change.path === file.path)), allExistingBytesPreservedDuringRun: true },
      dependencyProfile: { name: values.profile, actualManifests: originals.filter(file => ['package.json', 'package-lock.json'].includes(file.path)), intentionalManifestChanges: manifestChanges, profileSources, installedDependencies: loadedDependencies, loadedModules, installedTmp, installedFileInventory: depsBefore },
      additions: addedSources, profile: { chainId: Number(chainId), hardfork: 'Cancun', anvilSha256: reference.profile.anvilSha256, blockGasLimit: 100000000, transactionGasLimit: Number(gasLimit), enlargedLocalEnvelope: true, gasPrice: gasPrice.toString(), calibration: calibration.evidence },
      compiler: { version: solc.version(), binarySha256: reference.provenance.compiler.binarySha256, referenceSettings: baseInput.settings, variantSettings },
      oracles: { node: process.version, noble: '0.7.1', openssl: reference.provenance.openssl, exactRetainedInputHashes: true, officialCases: 14, officialAccepted: 2, officialRejected: 12, genericCases: 35, adapterCases: 2 },
      allocatorDesign: [
        'Only temporary allocations made after _f or _t entry are reclaimed, after digest bytes are captured as scalar stack values.',
        '_h has an outer checkpoint covering its pair buffer. _t restores its inner checkpoint first; _h then restores its own.',
        'Caller-owned Address objects, inputs, result structs, digest, FORS roots and WOTS endpoints precede checkpoints and remain allocated. This is not a loop-wide rewind or elimination of all allocation.',
        'Rollback assembly is unannotated. Upstream SHA512 assembly, prefix bytes, hash algorithms and address semantics are unchanged.',
      ],
      builds, compositions, results, fixedFixtureComparison: { referenceGas: fixed.reference.gasUsed, variantGas: fixed.variant.gasUsed, gasSaved: fixed.gasSaved, percentageSaved: fixed.percentageSaved },
      limitations: [
        'Unaudited allocation experiment with the same reviewed public inputs. Passing transcript and composition tests is not a proof of memory safety or production readiness.',
        'The declared 80M transaction and 100M block limits are enlarged local settings, not public network caps. No public RPC, operator keys, public transactions or deployed account changes are involved.',
        'Memory high-water use is unmeasured. Free-pointer restoration does not shrink EVM memory or reclaim caller allocations; it permits later temporary allocations to reuse an earlier range.',
        'All hash algorithms and one-shot seed prefixes are unchanged. Prefix-state reuse, broader allocator redesign and account integration remain separate work.',
        'Gas differences are actual receipt observations for identical calldata/runtime profiles, not a worst-case bound, Nitro fee estimate or suite-selection conclusion.',
        'The selected profile permits only its exact manifest pins. Every other enumerated historical file remains byte-identical; the enumerated historical, addition and profile files plus installed dependency bytes/links are checked before and after the run. Patched-profile manifest differences are recorded explicitly.',
      ],
    };
    await mkdir(dirname(output), { recursive: true }); await writeFile(output, JSON.stringify(report, null, 2) + '\n', { flag: 'wx', mode: 0o644 });
    console.log(JSON.stringify({ result: 'passed', pairedCases: results.length, compositionCases: compositions.length, fixedFixtureComparison: report.fixedFixtureComparison }));
  } finally { provider?.destroy(); await stop(node); await rm(temporary, { recursive: true, force: true }); }
}
main().catch(error => { console.error(`Memory probe stopped during ${phase}: ${error.message.replaceAll(root, '$PQ_SLH_VERIFIER/')}`); process.exitCode = 1; });
