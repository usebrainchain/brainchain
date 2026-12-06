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
import { sha512 } from '@noble/hashes/sha2.js';
import { slh_dsa_sha2_192s as slh } from '@noble/post-quantum/slh-dsa.js';
import { AbiCoder, Interface, JsonRpcProvider, Wallet, ZeroAddress, getBytes, hexlify, keccak256, parseEther, toQuantity } from 'ethers';
import solc from 'solc';
import { address as adrs, transcript } from './baseline/transcript.mjs';
import { boundaryLengths, seeds, suffix, continuation, cache } from './oracles.mjs';
import { retainedCases } from './baseline/memory-fixtures.mjs';

const root = fileURLToPath(new URL('./', import.meta.url));
const referenceHash = '3bde41a228b6def502181957e885ec8dc839d738c702902f33994309c4464a2c';
const hash = value => createHash('sha256').update(value).digest('hex');
const chainId = 31341n, gasPrice = 1000000000n, gasLimit = 80000000n;
const env = { PATH: '/usr/bin:/bin:/usr/sbin:/sbin', LC_ALL: 'C', OPENSSL_CONF: '/dev/null' };
const prefixHash = 'e921edbcd3c352b2444e43c2358596886937cbe741080476d1d85be5512712dd';
const baselineHash = '10c3797a84815d996df359867982dc70abe7289a2d8fb8204c9ef4753207bd08';
const ownFiles = ['.gitignore', 'baseline.json', 'derivation.json', 'package.json', 'package-lock.json', 'probe.mjs', 'prepare-intents.mjs', 'intents.json', 'oracles.mjs', 'prefix.test.mjs', 'src/Sha512Prefix.sol', 'src/SlhDsaSha2192sPrefix.sol', 'src/PrefixComposition.sol', 'src/PrefixContinuation.sol', 'src/TripleComposition.sol', 'src/FullHashComposition.sol'];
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
  const { values } = parseArgs({ options: { anvil: { type: 'string', default: '/tmp/brainchain-anvil-1.5.1/anvil' }, openssl: { type: 'string', default: '/opt/homebrew/opt/openssl@3/bin/openssl' }, out: { type: 'string', default: join(root, 'reports/budget.json') } } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists; choose --out NEW_FILE'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  assert(Number(process.versions.node.split('.')[0]) >= 24, 'Node 24 or newer required');
  const baselineBytes = await readFile(join(root, 'baseline.json')); assert.equal(hash(baselineBytes), baselineHash);
  const pins = JSON.parse(baselineBytes);
  for (const { origin, ...file } of pins.files) assert.deepEqual((await files([file.path]))[0], file, 'Pinned baseline changed');
  const referenceBytes = await readFile(join(root, 'baseline/reports/verifier.json')), prefixBytes = await readFile(join(root, 'reference/prefix.json'));
  assert.equal(hash(referenceBytes), referenceHash); assert.equal(hash(prefixBytes), prefixHash);
  const reference = JSON.parse(referenceBytes), previous = JSON.parse(prefixBytes);
  const sourcesBefore = await files([...new Set([...ownFiles, ...pins.files.map(file => file.path)])]), depsBefore = await dependencyInventory();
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
  const intentBytes = await readFile(join(root, 'intents.json')); assert.equal(hash(intentBytes), '8bdfce0c9796f0a5b7b2fa5da342c6df222d4d80ad9c655075f5c579a8edc1ac');
  const intentFixture = JSON.parse(intentBytes); assert.equal(intentFixture.version, 'brainchain.local-slh-sha2-192s-intents.v1');
  assert.equal(intentFixture.cases.length, 32); assert.equal(new Set(intentFixture.cases.map(item => item.publicKey)).size, 32);
  assert.equal(intentFixture.implementation.preparationSha256, hash(await readFile(join(root, 'prepare-intents.mjs'))));
  assert.equal(intentFixture.implementation.moduleSha256, loadedModules[0].sha256);
  const intents = intentFixture.cases.map((item, index) => {
    assert.deepEqual(Object.keys(item).sort(), ['context', 'expected', 'id', 'payload', 'publicKey', 'signature']); assert.equal(item.id, index + 1); assert.equal(item.expected, true);
    const input = Object.fromEntries([['key', 'publicKey'], ['signature', 'signature'], ['message', 'payload'], ['context', 'context']].map(([to, from]) => { assert(/^0x(?:[0-9a-f]{2})+$/.test(item[from])); return [to, Buffer.from(item[from].slice(2), 'hex')]; }));
    assert.equal(input.key.length, 48); assert.equal(input.signature.length, 16224); assert.equal(input.message.length, 32); assert.equal(hexlify(input.context), reference.publicFixture.context);
    const expected = transcript(input.key, input.signature, input.message, input.context); assert.equal(expected.valid, true); assert.equal(slh.verify(input.signature, input.message, input.key, { context: input.context }), true);
    return { ...input, row: { name: `generated fixed intent ${item.id}`, id: item.id, expected: true, transcript: expected } };
  });
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-slh-budget-'));
  let node, provider;
  try {
    phase = 'independent-oracles';
    for (const item of [...fixtures.cases.filter(item => !item.row.shapePolicyOnly), ...fixtures.adapters, ...positives, ...intents]) {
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
    const oldSources = Object.fromEntries(await Promise.all(['src/Sha512Prefix.sol', 'src/SlhDsaSha2192sPrefix.sol', 'src/PrefixComposition.sol', 'src/PrefixContinuation.sol'].map(async path => [path, { content: await readFile(join(root, 'reference', path), 'utf8') }])));
    const oldInput = { language: 'Solidity', sources: { ...baseSources, ...oldSources }, settings: previous.compiler.prefixSettings };
    const prior = compile(oldInput, 'src/SlhDsaSha2192sPrefix.sol', 'SlhDsaSha2192sPrefix'), priorBuild = previous.builds.find(item => item.name === prior.name);
    assert.equal(prior.compilerInputSha256, priorBuild.compilerInputSha256); assert.equal(keccak256(prior.runtime), priorBuild.runtimeCodeHash); assert.equal(keccak256(prior.bytecode), priorBuild.creationCodeHash);
    const newSources = Object.fromEntries(await Promise.all(ownFiles.filter(path => path.endsWith('.sol')).map(async path => [path, { content: await readFile(join(root, path), 'utf8') }])));
    const settings = structuredClone(reference.provenance.compiler.settings); settings.optimizer.runs = 10000; settings.outputSelection = Object.fromEntries(['SlhDsaSha2192sPrefix', 'PrefixComposition', 'PrefixContinuation', 'TripleComposition', 'FullHashComposition'].map(name => [`src/${name}.sol`, { [name]: ['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object'] }]));
    const prefixInput = { language: 'Solidity', sources: { ...baseSources, ...newSources }, settings };
    const prefix = compile(prefixInput, 'src/SlhDsaSha2192sPrefix.sol', 'SlhDsaSha2192sPrefix'), composition = compile(prefixInput, 'src/PrefixComposition.sol', 'PrefixComposition'), hashCheck = compile(prefixInput, 'src/PrefixContinuation.sol', 'PrefixContinuation'), tripleCheck = compile(prefixInput, 'src/TripleComposition.sol', 'TripleComposition'), fullCheck = compile(prefixInput, 'src/FullHashComposition.sol', 'FullHashComposition');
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
    for (const contract of [prior, prefix, composition, hashCheck, tripleCheck, fullCheck]) {
      const deployment = await mined(null, contract.bytecode, 10000000n); contract.address = deployment.receipt.contractAddress;
      assert.equal(await provider.send('eth_getCode', [contract.address, 'latest']), contract.runtime);
      builds.push({ role: contract === prior ? 'previous' : contract === prefix ? 'candidate' : 'test harness', name: contract.name, runtimeBytes: getBytes(contract.runtime).length, creationBytes: getBytes(contract.bytecode).length, runtimeCodeHash: keccak256(contract.runtime), creationCodeHash: keccak256(contract.bytecode), compilerInputSha256: contract.compilerInputSha256, warnings: contract.warnings, deployment: deployment.evidence });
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
    phase = 'full-sha512-and-memory'; const fullHashes = [];
    const hashVectors = JSON.parse(await readFile(join(root, 'baseline/hash-vectors.json'), 'utf8'));
    const officialHashes = hashVectors.cases.filter(item => item.algorithm === 'sha512'); assert.equal(officialHashes.length, 9);
    const fullCases = [...officialHashes.map(item => ({ name: item.name, input: Buffer.from(item.inputHex, 'hex'), expected: '0x' + item.outputHex, official: true })),
      ...[0, 1, 7, 8, 15, 16, 23, 24, 31, 32, 63, 64, 70, 95, 96, 110, 111, 112, 113, 116, 127, 128, 129, 255, 256, 430, 1246, 8192, 8521].map(length => ({ name: `full-sha512-${length}`, input: suffix(length), official: false }))];
    const zeroDigest = '0x' + createHash('sha512').update(Buffer.alloc(64)).digest('hex');
    for (const item of fullCases) {
      const expected = '0x' + createHash('sha512').update(item.input).digest('hex');
      if (item.official) assert.equal(expected, item.expected);
      assert.equal(hexlify(sha512(item.input)), expected);
      const nativeHash = spawnSync(openssl, ['dgst', '-sha512', '-binary'], { env, input: item.input, timeout: 30000, maxBuffer: 1024, stdio: ['pipe', 'pipe', 'pipe'] });
      assert(!nativeHash.error && nativeHash.signal === null); assert.equal(nativeHash.status, 0); assert.equal(nativeHash.stderr.length, 0); assert.equal(hexlify(nativeHash.stdout), expected);
      const coder = AbiCoder.defaultAbiCoder(), sentinel = coder.encode(['bytes', 'uint256'], [hexlify(item.input), 0x123456789n]);
      const live = keccak256(coder.encode(['bytes', 'bytes'], [hexlify(item.input), sentinel]));
      const data = fullCheck.iface.encodeFunctionData('check', [hexlify(item.input)]), { evidence } = await mined(fullCheck.address, data, 10000000n);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed));
      const result = fullCheck.iface.decodeFunctionResult('check', trace.output)[0];
      assert.equal(result.first[0] + result.first[1].slice(2), expected); assert.equal(result.repeated[0] + result.repeated[1].slice(2), expected);
      assert.equal(result.zeros[0] + result.zeros[1].slice(2), zeroDigest); assert.equal(result.liveBefore, live); assert.equal(result.liveAfter, live); assert.equal(result.zeroHash, keccak256(Buffer.alloc(64))); assert.equal(result.finalPointer - result.checkpoint, 96n);
      fullHashes.push({ name: item.name, inputBytes: item.input.length, inputSha256: hash(item.input), official: item.official, expected, checks: { node: true, noble: true, openssl: true, repeatedAndZeroDigests: true, liveMemoryAndAllocatorPreserved: true, dirtyPaddingIgnored: true }, ...evidence });
    }
    phase = 'packed-hash-composition'; const triples = [];
    for (const seed of seeds) for (let pattern = 0; pattern < 21; ++pattern) {
      const inputs = Array.from({ length: 3 }, (_, lane) => Buffer.from(Array.from({ length: 70 }, (_, byte) => pattern === 0 ? 0 : pattern === 1 ? 255 : pattern === 2 ? [0, 255, 85][lane] : (pattern * 31 + byte * 17 + lane * 71) % 256)));
      const changed = Buffer.from(inputs[0]); changed[0] ^= 1;
      const expected = [];
      for (const input of [...inputs, changed]) {
        const framed = Buffer.concat([seed, Buffer.alloc(104), input]), nodeDigest = createHash('sha512').update(framed).digest();
        assert.equal(hexlify(sha512(framed)), hexlify(nodeDigest));
        const nativeHash = spawnSync(openssl, ['dgst', '-sha512', '-binary'], { env, input: framed, timeout: 30000, maxBuffer: 1024, stdio: ['pipe', 'pipe', 'pipe'] });
        assert(!nativeHash.error && nativeHash.signal === null); assert.equal(nativeHash.status, 0); assert.equal(nativeHash.stderr.length, 0); assert.equal(hexlify(nativeHash.stdout), hexlify(nodeDigest));
        expected.push(hexlify(nodeDigest.subarray(0, 24)));
      }
      const rawCache = cache(seed), coder = AbiCoder.defaultAbiCoder(), encodedInputs = inputs.map(hexlify);
      const sentinel = coder.encode(['bytes', 'bytes', 'bytes', 'uint256'], [...encodedInputs, 0x123456789n]);
      const live = keccak256(coder.encode(['tuple(bytes first,bytes second,bytes third,bytes sentinel,bytes32[2] cache)'], [[...encodedInputs, sentinel, [rawCache.slice(0, 66), '0x' + rawCache.slice(66)]]]));
      const data = tripleCheck.iface.encodeFunctionData('check', [hexlify(seed), ...encodedInputs]), { evidence } = await mined(tripleCheck.address, data, 5000000n);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed));
      const result = tripleCheck.iface.decodeFunctionResult('check', trace.output)[0];
      assert.deepEqual([...result.first], expected.slice(0, 3)); assert.deepEqual([...result.reversed], expected.slice(0, 3).reverse());
      assert.deepEqual([...result.mutated], [expected[3], expected[1], expected[2]]);
      assert.equal(result.liveBefore, live); assert.equal(result.liveAfter, live); assert.equal(result.zeroHash, keccak256(Buffer.alloc(64))); assert.equal(result.finalPointer - result.checkpoint, 96n);
      triples.push({ seed: hexlify(seed), pattern, inputSha256: inputs.map(hash), expected, liveMemoryHash: live, checks: { node: true, noble: true, openssl: true, permutation: true, laneIndependence: true, cacheAndInputsUnchanged: true, allocatorAndZeroSlotPreserved: true, dirtyPaddingIgnored: true }, ...evidence });
    }
    phase = 'paired-transcript-gate';
    for (const item of fixtures.cases) for (const contract of [prior, prefix]) {
      const data = contract.iface.encodeFunctionData('transcript', [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)]);
      const output = await provider.send('eth_call', [{ to: contract.address, data, gas: toQuantity(gasLimit) }, 'latest']); checkTranscript(contract.iface.decodeFunctionResult('transcript', output)[0], item.row.transcript);
    }
    console.log(JSON.stringify({ continuationCases: continuations.length, compositionCases: compositions.length, pairedTranscriptCases: fixtures.cases.length, result: 'passed' }));
    phase = 'paired-mined-gas'; const results = [];
    for (const [method, cases] of [['verifyPure', fixtures.cases], ['verifyDigest', fixtures.adapters]]) for (const item of cases) {
      const args = method === 'verifyPure' ? [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)] : [hexlify(item.key), hexlify(item.signature), hexlify(item.message)];
      const pair = {};
      for (const [label, contract] of [['previous', prior], ['candidate', prefix]]) {
        const data = contract.iface.encodeFunctionData(method, args), { evidence } = await mined(contract.address, data);
        const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed)); assert.equal(contract.iface.decodeFunctionResult(method, trace.output)[0], item.row.expected);
        const calldata = cost(data); if (item.row.name.startsWith('128 KiB')) assert(evidence.gasUsed - calldata.intrinsicGas < 20000);
        pair[label] = { ...evidence, calldata, executionGasNetOfRefunds: evidence.gasUsed - calldata.intrinsicGas };
      }
      assert.equal(pair.previous.gasUsed, previous.results.find(row => row.name === item.row.name && row.method === method).prefix.gasUsed);
      results.push({ name: item.row.name, method, expected: item.row.expected, inputSha256: Object.fromEntries(['key', 'signature', 'message', 'context'].map(field => [field, hash(item[field])])),
        ...pair, savedFromPrevious: pair.previous.gasUsed - pair.candidate.gasUsed });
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
    phase = 'generated-fixed-intent-budget'; const intentResults = [];
    for (const item of intents) {
      const transcriptData = prefix.iface.encodeFunctionData('transcript', [hexlify(item.key), hexlify(item.signature), hexlify(item.message), hexlify(item.context)]);
      const output = await provider.send('eth_call', [{ to: prefix.address, data: transcriptData, gas: toQuantity(gasLimit) }, 'latest']); checkTranscript(prefix.iface.decodeFunctionResult('transcript', output)[0], item.row.transcript);
      const data = prefix.iface.encodeFunctionData('verifyDigest', [hexlify(item.key), hexlify(item.signature), hexlify(item.message)]), { evidence } = await mined(prefix.address, data, 12000000n);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]); assert(!trace.error); assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed)); assert.equal(prefix.iface.decodeFunctionResult('verifyDigest', trace.output)[0], true);
      assert(evidence.gasUsed < 12000000);
      intentResults.push({ id: item.row.id, expected: true, transcript: item.row.transcript, inputSha256: Object.fromEntries(['key', 'signature', 'message', 'context'].map(field => [field, hash(item[field])])), oracles: { noble: true, openssl: true, nodeTranscript: true }, ...evidence, calldata: cost(data), verificationResult: true });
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
      version: 'brainchain.local-slh-sha2-192s-budget.v1', recordedAt: new Date().toISOString(), result: 'passed', environment: 'isolated nonforked Anvil; no public-chain broadcast',
      provenance: { baselineSha256: baselineHash, referenceReportSha256: referenceHash, prefixReportSha256: prefixHash, sources: sourcesBefore, dependencies, installedTmp: { version: '0.2.7', packageSha256: hash(tmpBytes) }, loadedModules, installedFileInventory: depsBefore, allEnumeratedBytesPreserved: true },
      profile: { chainId: Number(chainId), hardfork: 'Cancun', anvilSha256: reference.profile.anvilSha256, blockGasLimit: 100000000, transactionGasLimit: Number(gasLimit), enlargedLocalEnvelope: true, gasPrice: gasPrice.toString(), calibration: calibration.evidence },
      compiler: { version: solc.version(), binarySha256: reference.provenance.compiler.binarySha256, previousSettings: oldInput.settings, candidateSettings: settings },
      oracles: { node: process.version, noble: '0.7.1', nobleHashes: '2.4.0', openssl: reference.provenance.openssl, originalOfficialCases: 14, originalOfficialAccepted: 2, originalOfficialRejected: 12, genericCases: 35, adapterCases: 2, additionalOfficialPositiveCases: 14, generatedFixedIntentCases: 32 },
      design: JSON.parse(await readFile(join(root, 'derivation.json'), 'utf8')),
      builds, continuations, compositions, fullHashes, triples, results, additionalPositives, intentResults, budgetOutcomes,
      fixedFixtureComparison: { previousGas: comparison.previous.gasUsed, candidateGas: comparison.candidate.gasUsed, savedFromPrevious: comparison.savedFromPrevious },
      limitations: [
        'Unaudited local verification-cost experiment. Passing retained vectors, independent continuation oracles and composition tests is not a proof of cryptographic correctness, memory safety or production readiness.',
        'The 80M transaction and 100M block limits are deliberately enlarged local settings, not public network caps. Lower-budget outcomes are actual transactions on the same isolated node.',
        'No public RPC, operator keys, public transactions, deployed account changes or algorithm-selection decision are involved.',
        'Memory high-water use is unmeasured. Pointer restoration does not shrink EVM memory or reclaim caller-owned allocations.',
        'Receipt gas is an observation for these exact inputs, runtime and compiler settings, not a worst-case bound or Nitro fee estimate.',
      ],
    };
    await mkdir(dirname(output), { recursive: true }); await writeFile(output, JSON.stringify(report, null, 2) + '\n', { flag: 'wx', mode: 0o644 });
    console.log(JSON.stringify({ result: 'passed', pairedCases: results.length, tripleCases: triples.length, fullHashCases: fullHashes.length, fixedIntentCases: intentResults.length, additionalPositives: additionalPositives.length, continuationCases: continuations.length, compositionCases: compositions.length, fixedFixtureComparison: report.fixedFixtureComparison, budgetOutcomes: budgetOutcomes.map(({ signedGasLimit, status, verificationResult }) => ({ signedGasLimit, status, verificationResult })) }));
  } finally { provider?.destroy(); await stop(node); await rm(temporary, { recursive: true, force: true }); }
}
main().catch(error => { console.error(`Budget probe stopped during ${phase}: ${error.message.replaceAll(root, '$PQ_SLH_BUDGET/')}`); process.exitCode = 1; });
