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
import { address as adrs, transcript } from './baseline/transcript.mjs';
import { boundaryLengths, seeds, suffix, continuation } from './oracles.mjs';
import { retainedCases } from './baseline/memory-fixtures.mjs';

const root = fileURLToPath(new URL('./', import.meta.url));
const referenceHash = '3bde41a228b6def502181957e885ec8dc839d738c702902f33994309c4464a2c';
const hash = value => createHash('sha256').update(value).digest('hex');
const chainId = 31341n, gasPrice = 1000000000n, gasLimit = 80000000n;
const env = { PATH: '/usr/bin:/bin:/usr/sbin:/sbin', LC_ALL: 'C', OPENSSL_CONF: '/dev/null' };
const memoryHash = '59d08dd1af42283bc1482eeb36a45a64f2962b144a15e7fa0cb81ef378c372c9';
const baselineHash = 'ed07090f0f915a5afd7b8d25d3affdeb4fbce40d33462803a758e38b53abf474';
const ownFiles = ['.gitignore', 'baseline.json', 'derivation.json', 'package.json', 'package-lock.json', 'probe.mjs', 'oracles.mjs', 'prefix.test.mjs', 'src/Sha512Prefix.sol', 'src/SlhDsaSha2192sPrefix.sol', 'src/PrefixComposition.sol', 'src/PrefixContinuation.sol'];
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
  const { values } = parseArgs({ options: { anvil: { type: 'string', default: '/tmp/brainchain-anvil-1.5.1/anvil' }, openssl: { type: 'string', default: '/opt/homebrew/opt/openssl@3/bin/openssl' }, out: { type: 'string', default: join(root, 'reports/prefix.json') } } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists; choose --out NEW_FILE'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  assert(Number(process.versions.node.split('.')[0]) >= 24, 'Node 24 or newer required');
  const baselineBytes = await readFile(join(root, 'baseline.json')); assert.equal(hash(baselineBytes), baselineHash);
  const pins = JSON.parse(baselineBytes);
  for (const { origin, ...file } of pins.files) assert.deepEqual((await files([file.path]))[0], file, 'Pinned baseline changed');
  const referenceBytes = await readFile(join(root, 'baseline/reports/verifier.json')), memoryBytes = await readFile(join(root, 'baseline/reports/memory-tmp-0.2.7.json'));
  assert.equal(hash(referenceBytes), referenceHash); assert.equal(hash(memoryBytes), memoryHash);
  const reference = JSON.parse(referenceBytes), memory = JSON.parse(memoryBytes);
  const sourcesBefore = await files([...ownFiles, ...pins.files.map(file => file.path)]), depsBefore = await dependencyInventory();
  const dependencies = [];
  for (const dependency of reference.provenance.dependencies) {
    const bytes = await readFile(join(root, `node_modules/${dependency.package}/package.json`));
    const actual = { package: dependency.package, version: JSON.parse(bytes).version, packageSha256: hash(bytes) };
    assert.deepEqual(actual, dependency); dependencies.push(actual);
  }
  const tmpBytes = await readFile(join(root, 'node_modules/tmp/package.json'));
  assert.equal(JSON.parse(tmpBytes).version, '0.2.7'); assert.equal(hash(tmpBytes), '58dddc0fa17fbd6f4329189ffcd66d7c4a6c0487896accaf4e9853ba7462df2c');
  const hashPackageBytes = await readFile(join(root, 'node_modules/@noble/hashes/package.json')), hashPackage = JSON.parse(hashPackageBytes);
  assert.equal(hashPackage.version, '2.4.0'); assert.equal(hash(hashPackageBytes), '3e361734f5269de162fa362483d7f45dee7efb533ec217157945338f7591baaf');
  dependencies.push({ package: '@noble/hashes', version: hashPackage.version, packageSha256: hash(hashPackageBytes) });
  const loadedModules = [];
  for (const specifier of ['@noble/post-quantum/slh-dsa.js', '@noble/hashes/sha2.js', 'ethers', 'solc']) {
    const path = await realpath(fileURLToPath(import.meta.resolve(specifier))), directory = await realpath(root);
    assert(path.startsWith(join(directory, 'node_modules') + '/'));
    loadedModules.push({ specifier, path: path.slice(directory.length + 1), sha256: hash(await readFile(path)) });
  }
  assert.equal(loadedModules[0].sha256, reference.provenance.nobleSourceSha256);
  assert.equal(loadedModules[1].sha256, '471746bba6ec4c6238ca41358d1d3b40b6ff31cf3363f0b4d550c649c1a8e83b');
  assert.equal(hash(await readFile(join(root, 'node_modules/@noble/hashes/_md.js'))), '60cf3010fda89e3e4d3f0e7ff1ce249e9c467f34b4fd41b6fd6101d9f69be763');
  const anvil = await realpath(values.anvil), openssl = await realpath(values.openssl);
  assert.equal(hash(await readFile(anvil)), reference.profile.anvilSha256);
  assert.equal(hash(await readFile(openssl)), reference.provenance.openssl.binarySha256);
  assert.equal(solc.version(), reference.provenance.compiler.version);
  assert.equal(hash(await readFile(join(root, 'node_modules/solc/soljson.js'))), reference.provenance.compiler.binarySha256);
  const vectors = JSON.parse(await readFile(join(root, 'baseline/vectors.json'))), fixtures = retainedCases(reference, vectors);
  for (const item of fixtures.cases) { assert.deepEqual(transcript(item.key, item.signature, item.message, item.context), item.row.transcript); if (!item.row.shapePolicyOnly) assert.equal(slh.verify(item.signature, item.message, item.key, { context: item.context }), item.row.expected); }
  for (const item of fixtures.adapters) assert.equal(slh.verify(item.signature, item.message, item.key, { context: item.context }), item.row.expected);
  const coverage = JSON.parse(await readFile(join(root, 'coverage.json'))); assert.equal(coverage.cases.length, 14);
  assert.deepEqual(coverage.cases.map(item => [item.tgId, item.tcId]), [...Array.from({ length: 7 }, (_, i) => [21, 176 + i]), ...Array.from({ length: 7 }, (_, i) => [57, 488 + i])]);
  const positives = coverage.cases.map(item => {
    const input = Object.fromEntries([['key', 'pk'], ['signature', 'signature'], ['message', 'message'], ['context', 'context']].map(([to, from]) => [to, Buffer.from(item[from], 'hex')]));
    assert.equal(item.expected, true); assert.equal(input.key.length, 48); assert.equal(input.signature.length, 16224); assert(input.message.length <= 8192 && input.context.length <= 255);
    const expected = transcript(input.key, input.signature, input.message, input.context); assert.equal(expected.valid, true);
    assert.equal(slh.verify(input.signature, input.message, input.key, { context: input.context }), true);
    return { ...input, row: { name: `NIST sigGen group${item.tgId} case${item.tcId}`, tgId: item.tgId, tcId: item.tcId, expected: true, transcript: expected } };
  });
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-slh-prefix-'));
  let node, provider;
  try {
    phase = 'independent-oracles';
    for (const item of [...fixtures.cases.filter(item => !item.row.shapePolicyOnly), ...fixtures.adapters, ...positives]) {
      await writeFile(join(temporary, 'public.der'), Buffer.concat([Buffer.from('3040300b0609608648016503040316033100', 'hex'), item.key]));
      await writeFile(join(temporary, 'signature.bin'), item.signature); await writeFile(join(temporary, 'message.bin'), item.message);
      const result = native(openssl, ['pkeyutl', '-verify', '-provider', 'default', '-pubin', '-keyform', 'DER', '-inkey', join(temporary, 'public.der'), '-rawin', '-in', join(temporary, 'message.bin'), '-sigfile', join(temporary, 'signature.bin'), '-pkeyopt', `hexcontext-string:${item.context.toString('hex')}`]);
      const text = result.stdout + result.stderr;
      const accepted = result.status === 0 && text.includes('Signature Verified Successfully') && !text.includes('Signature Verification Failure');
      const rejected = result.status === 1 && text.includes('Signature Verification Failure') && !text.includes('Signature Verified Successfully');
      assert(accepted || rejected); assert.equal(accepted, item.row.expected);
    }
    phase = 'compilation';
    const baseSources = Object.fromEntries(await Promise.all(reference.provenance.sources.filter(file => file.path.endsWith('.sol')).map(async file => [file.path, { content: await readFile(join(root, file.path.startsWith('vendor/') ? file.path : 'baseline/' + file.path), 'utf8') }])));
    const baseInput = { language: 'Solidity', sources: baseSources, settings: reference.provenance.compiler.settings };
    assert.equal(hash(JSON.stringify(baseInput)), reference.provenance.compiler.standardInputSha256);
    function compile(input, source, name) {
      const output = JSON.parse(solc.compile(JSON.stringify(input))); assert.equal(output.errors?.filter(error => error.severity === 'error').length ?? 0, 0, JSON.stringify(output.errors));
      const contract = output.contracts[source][name], bytecode = '0x' + contract.evm.bytecode.object, runtime = '0x' + contract.evm.deployedBytecode.object;
      assert(getBytes(bytecode).length <= 49152 && getBytes(runtime).length <= 24576);
      return { name, bytecode, runtime, iface: new Interface(contract.abi), compilerInputSha256: hash(JSON.stringify(input)), warnings: output.errors?.filter(error => error.severity === 'warning').map(error => error.errorCode) ?? [] };
    }
    const baseline = compile(baseInput, 'src/SlhDsaSha2192s.sol', 'SlhDsaSha2192s');
    assert.equal(keccak256(baseline.runtime), reference.build.runtimeCodeHash); assert.equal(keccak256(baseline.bytecode), reference.build.creationCodeHash);
    const memorySources = Object.fromEntries(await Promise.all(['src/SlhDsaSha2192sMemory.sol', 'src/MemoryComposition.sol'].map(async path => [path, { content: await readFile(join(root, 'baseline', path), 'utf8') }])));
    const memoryInput = { language: 'Solidity', sources: { ...baseSources, ...memorySources }, settings: memory.compiler.variantSettings };
    const prior = compile(memoryInput, 'src/SlhDsaSha2192sMemory.sol', 'SlhDsaSha2192sMemory'), priorBuild = memory.builds.find(item => item.name === prior.name);
    assert.equal(prior.compilerInputSha256, priorBuild.compilerInputSha256); assert.equal(keccak256(prior.runtime), priorBuild.runtimeCodeHash); assert.equal(keccak256(prior.bytecode), priorBuild.creationCodeHash);
    const newSources = Object.fromEntries(await Promise.all(ownFiles.filter(path => path.endsWith('.sol')).map(async path => [path, { content: await readFile(join(root, path), 'utf8') }])));
    const settings = structuredClone(reference.provenance.compiler.settings); settings.outputSelection = Object.fromEntries(['SlhDsaSha2192sPrefix', 'PrefixComposition', 'PrefixContinuation'].map(name => [`src/${name}.sol`, { [name]: ['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object'] }]));
    const prefixInput = { language: 'Solidity', sources: { ...baseSources, ...newSources }, settings };
    const prefix = compile(prefixInput, 'src/SlhDsaSha2192sPrefix.sol', 'SlhDsaSha2192sPrefix'), composition = compile(prefixInput, 'src/PrefixComposition.sol', 'PrefixComposition'), hashCheck = compile(prefixInput, 'src/PrefixContinuation.sol', 'PrefixContinuation');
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
    async function mined(to, data, cap = gasLimit, allowFailure = false) {
      assert.equal(BigInt(await provider.send('eth_chainId', [])), chainId);
      const nonce = Number(BigInt(await provider.send('eth_getTransactionCount', [wallet.address, 'pending'])));
      const tx = await wallet.sendTransaction({ chainId, type: 0, gasPrice, gasLimit: cap, nonce, to, data, value: 0n });
      for (let attempt = 0; attempt < 200; attempt++) {
        const receipt = await provider.send('eth_getTransactionReceipt', [tx.hash]); if (!receipt) { await delay(50); continue; }
        if (!allowFailure) assert.equal(receipt.status, '0x1'); else assert(['0x0', '0x1'].includes(receipt.status)); assert(BigInt(receipt.gasUsed) <= cap); assert.equal((await provider.send('eth_getBlockByNumber', [receipt.blockNumber, false])).hash, receipt.blockHash);
        const transaction = await provider.send('eth_getTransactionByHash', [tx.hash]); assert.equal(transaction.input, data.toLowerCase()); assert.equal(BigInt(transaction.gas), cap);
        return { receipt, evidence: { transactionHash: tx.hash, blockHash: receipt.blockHash, blockNumber: Number(BigInt(receipt.blockNumber)), gasUsed: Number(BigInt(receipt.gasUsed)), signedGasLimit: Number(cap), status: Number(BigInt(receipt.status)) } };
      }
      throw new Error('Local receipt timeout');
    }
    const calibration = await mined(ZeroAddress, '0x' + 'ab'.repeat(1024), 100000n); assert.equal(calibration.evidence.gasUsed, 37384);
    const builds = [];
    for (const contract of [baseline, prior, prefix, composition, hashCheck]) {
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
    phase = 'continuation-boundaries'; const continuations = [];
    for (const seed of seeds) for (const length of boundaryLengths) {
      const input = suffix(length), expected = continuation(seed, input), data = hashCheck.iface.encodeFunctionData('check', [hexlify(seed), hexlify(input)]);
      const changed = Buffer.from(seed); changed[23] ^= 1;
      for (const [prefixSeed, suffixBytes, field] of [[seed, input, 'first'], [changed, input, 'mutated'], [seed, Buffer.alloc(64), 'zeros']]) {
        const nativeHash = spawnSync(openssl, ['dgst', '-sha512', '-binary'], { env, input: Buffer.concat([prefixSeed, Buffer.alloc(104), suffixBytes]), timeout: 30000, maxBuffer: 1024, stdio: ['pipe', 'pipe', 'pipe'] });
        assert(!nativeHash.error && nativeHash.signal === null); assert.equal(nativeHash.status, 0); assert.equal(nativeHash.stderr.length, 0); assert.equal(nativeHash.stdout.length, 64);
        assert.equal(hexlify(nativeHash.stdout), expected[field]);
      }
      const { evidence } = await mined(hashCheck.address, data);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed));
      const result = hashCheck.iface.decodeFunctionResult('check', trace.output)[0];
      for (const field of ['cache', 'first', 'repeated', 'mutated', 'zeros']) assert.equal(result[field][0] + result[field][1].slice(2), expected[field]);
      assert.equal(result.liveBefore, expected.live); assert.equal(result.liveAfter, expected.live); assert.equal(result.zeroHash, expected.zeroHash); assert.equal(result.finalPointer - result.checkpoint, 96n);
      continuations.push({ seed: hexlify(seed), suffixBytes: length, suffixSha256: hash(input), dirtyPadding: length % 32 !== 0, expected,
        checkpoint: result.checkpoint.toString(), finalPointer: result.finalPointer.toString(), oracles: { node: true, nobleDigest: true, openssl: true, nobleRawCache: true }, allOraclesAndLifetimeChecksPassed: true, ...evidence });
    }
    phase = 'paired-transcript-gate';
    for (const item of fixtures.cases) for (const contract of [baseline, prior, prefix]) {
      const data = contract.iface.encodeFunctionData('transcript', [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)]);
      const output = await provider.send('eth_call', [{ to: contract.address, data, gas: toQuantity(gasLimit) }, 'latest']); checkTranscript(contract.iface.decodeFunctionResult('transcript', output)[0], item.row.transcript);
    }
    console.log(JSON.stringify({ continuationCases: continuations.length, compositionCases: compositions.length, pairedTranscriptCases: fixtures.cases.length, result: 'passed' }));
    phase = 'paired-mined-gas'; const results = [];
    for (const [method, cases] of [['verifyPure', fixtures.cases], ['verifyDigest', fixtures.adapters]]) for (const item of cases) {
      const args = method === 'verifyPure' ? [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)] : [hexlify(item.key), hexlify(item.signature), hexlify(item.message)];
      const pair = {};
      for (const [label, contract] of [['reference', baseline], ['memory', prior], ['prefix', prefix]]) {
        const data = contract.iface.encodeFunctionData(method, args), { evidence } = await mined(contract.address, data);
        const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed)); assert.equal(contract.iface.decodeFunctionResult(method, trace.output)[0], item.row.expected);
        const calldata = cost(data); if (item.row.name.startsWith('128 KiB')) assert(evidence.gasUsed - calldata.intrinsicGas < 20000);
        pair[label] = { ...evidence, calldata, executionGasNetOfRefunds: evidence.gasUsed - calldata.intrinsicGas };
      }
      assert.equal(pair.reference.gasUsed, item.row.gasUsed);
      assert.equal(pair.memory.gasUsed, memory.results.find(row => row.name === item.row.name && row.method === method).variant.gasUsed);
      results.push({ name: item.row.name, method, expected: item.row.expected, inputSha256: Object.fromEntries(['key', 'signature', 'message', 'context'].map(field => [field, hash(item[field])])),
        ...pair, savedFromReference: pair.reference.gasUsed - pair.prefix.gasUsed, savedFromMemory: pair.memory.gasUsed - pair.prefix.gasUsed });
    }
    phase = 'additional-positive-coverage'; const additionalPositives = [];
    for (const item of positives) {
      const args = [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)];
      const transcriptData = prefix.iface.encodeFunctionData('transcript', args), output = await provider.send('eth_call', [{ to: prefix.address, data: transcriptData, gas: toQuantity(gasLimit) }, 'latest']);
      checkTranscript(prefix.iface.decodeFunctionResult('transcript', output)[0], item.row.transcript);
      const data = prefix.iface.encodeFunctionData('verifyPure', args), { evidence } = await mined(prefix.address, data), trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]);
      assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed)); assert.equal(prefix.iface.decodeFunctionResult('verifyPure', trace.output)[0], true);
      const calldata = cost(data);
      additionalPositives.push({ ...item.row, inputSha256: Object.fromEntries(['key', 'signature', 'message', 'context'].map(field => [field, hash(item[field])])), oracles: { noble: true, openssl: true, nodeTranscript: true }, ...evidence, calldata, executionGasNetOfRefunds: evidence.gasUsed - calldata.intrinsicGas });
    }
    phase = 'lower-budget-observations'; const budgetOutcomes = [], fixed = fixtures.adapters.find(item => item.row.expected);
    for (const cap of [12000000n, 30000000n]) {
      const data = prefix.iface.encodeFunctionData('verifyDigest', [hexlify(fixed.key), hexlify(fixed.signature), hexlify(fixed.message)]), { evidence } = await mined(prefix.address, data, cap, true);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed));
      let verificationResult = null, classification;
      if (evidence.status === 1) { assert(!trace.error); verificationResult = prefix.iface.decodeFunctionResult('verifyDigest', trace.output)[0]; assert.equal(verificationResult, true); classification = 'completed valid verification'; }
      else { assert.equal(BigInt(evidence.gasUsed), cap); assert(/out of gas/i.test(trace.error)); classification = 'mined out of gas; no verification verdict'; }
      budgetOutcomes.push({ profile: cap === 12000000n ? 'existing ML relay profile; not a chain cap' : 'comparison budget; not a chain cap', ...evidence, classification, verificationResult, calldata: cost(data), traceError: trace.error ?? null });
    }
    phase = 'preservation-checks'; assert.deepEqual(await files(sourcesBefore.map(file => file.path)), sourcesBefore); assert.deepEqual(await dependencyInventory(), depsBefore);
    assert.equal(hash(await readFile(anvil)), reference.profile.anvilSha256); assert.equal(hash(await readFile(openssl)), reference.provenance.openssl.binarySha256);
    const comparison = results.find(item => item.method === 'verifyDigest' && item.expected);
    const report = {
      version: 'brainchain.local-slh-sha2-192s-prefix.v1', recordedAt: new Date().toISOString(), result: 'passed', environment: 'isolated nonforked Anvil; no public-chain broadcast',
      provenance: { baselineSha256: baselineHash, referenceReportSha256: referenceHash, memoryReportSha256: memoryHash, sources: sourcesBefore, dependencies, installedTmp: { version: '0.2.7', packageSha256: hash(tmpBytes) }, loadedModules, installedFileInventory: depsBefore, allEnumeratedBytesPreserved: true },
      profile: { chainId: Number(chainId), hardfork: 'Cancun', anvilSha256: reference.profile.anvilSha256, blockGasLimit: 100000000, transactionGasLimit: Number(gasLimit), enlargedLocalEnvelope: true, gasPrice: gasPrice.toString(), calibration: calibration.evidence },
      compiler: { version: solc.version(), binarySha256: reference.provenance.compiler.binarySha256, referenceSettings: baseInput.settings, memorySettings: memoryInput.settings, prefixSettings: settings },
      oracles: { node: process.version, noble: '0.7.1', nobleHashes: '2.4.0', openssl: reference.provenance.openssl, originalOfficialCases: 14, originalOfficialAccepted: 2, originalOfficialRejected: 12, genericCases: 35, adapterCases: 2, additionalOfficialPositiveCases: 14 },
      cacheDesign: [
        'A raw unpadded seed24||zero104 block is compressed once. Both packed 256-bit words retain all eight 64-bit chaining words.',
        'Every finish reads the cached state into independent stack working words and pads the suffix with the complete (128 + suffix.length) * 8 bit length. No finalized digest is cached.',
        'Seed temporary memory is reclaimed before the returned state is allocated. Caller-live prefix and inputs remain below each narrow H/T checkpoint. F and Hmsg are unchanged.',
        'All derived assembly remains unannotated. The pinned original compression constants, schedule, rounds and feed-forward are unchanged.',
      ],
      builds, continuations, compositions, results, additionalPositives, budgetOutcomes,
      fixedFixtureComparison: { referenceGas: comparison.reference.gasUsed, memoryGas: comparison.memory.gasUsed, prefixGas: comparison.prefix.gasUsed, savedFromReference: comparison.savedFromReference, savedFromMemory: comparison.savedFromMemory },
      limitations: [
        'Unaudited local prefix-state experiment. Passing retained vectors, independent continuation oracles and composition tests is not a proof of cryptographic correctness, memory safety or production readiness.',
        'The 80M transaction and 100M block limits are deliberately enlarged local settings, not public network caps. Lower-budget outcomes are actual transactions on the same isolated node.',
        'No public RPC, operator keys, public transactions, deployed account changes or algorithm-selection decision are involved.',
        'Memory high-water use is unmeasured. Pointer restoration does not shrink EVM memory or reclaim caller-owned allocations.',
        'Receipt gas is an observation for these exact inputs, runtime and compiler settings, not a worst-case bound or Nitro fee estimate.',
      ],
    };
    await mkdir(dirname(output), { recursive: true }); await writeFile(output, JSON.stringify(report, null, 2) + '\n', { flag: 'wx', mode: 0o644 });
    console.log(JSON.stringify({ result: 'passed', pairedCases: results.length, additionalPositives: additionalPositives.length, continuationCases: continuations.length, compositionCases: compositions.length, fixedFixtureComparison: report.fixedFixtureComparison, budgetOutcomes: budgetOutcomes.map(({ signedGasLimit, status, verificationResult }) => ({ signedGasLimit, status, verificationResult })) }));
  } finally { provider?.destroy(); await stop(node); await rm(temporary, { recursive: true, force: true }); }
}
main().catch(error => { console.error(`Prefix probe stopped during ${phase}: ${error.message.replaceAll(root, '$PQ_SLH_PREFIX/')}`); process.exitCode = 1; });
