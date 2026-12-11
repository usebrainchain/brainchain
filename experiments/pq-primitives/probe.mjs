import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { lstat, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { sha512 } from '@noble/hashes/sha2.js';
import { shake256 } from '@noble/hashes/sha3.js';
import { AbiCoder, Interface, JsonRpcProvider, Wallet, ZeroAddress, getBytes, hexlify, keccak256, parseEther, toQuantity } from 'ethers';
import solc from 'solc';

const root = fileURLToPath(new URL('./', import.meta.url));
const chainId = 31338n;
const gasLimit = 10_000_000n;
const gasPrice = 1_000_000_000n;
const hash = data => createHash('sha256').update(data).digest('hex');
const nativeEnv = { PATH: '/usr/bin:/bin:/usr/sbin:/sbin', LC_ALL: 'C', OPENSSL_CONF: '/dev/null' };
const compilerSettings = {
  optimizer: { enabled: true, runs: 200 }, evmVersion: 'cancun',
  metadata: { bytecodeHash: 'none', appendCBOR: false },
};
let phase = 'inputs';

function native(binary, args, input) {
  const result = spawnSync(binary, args, { input, env: nativeEnv, timeout: 30_000, maxBuffer: 1_000_000, stdio: ['pipe', 'pipe', 'pipe'] });
  assert(!result.error && !result.signal && result.status === 0, 'Native invocation failed');
  return result.stdout;
}

async function binaryPath(value) {
  if (value.includes('/')) return realpath(value);
  for (const directory of (process.env.PATH ?? '').split(':')) {
    try { return await realpath(join(directory, value)); }
    catch (error) { if (error.code !== 'ENOENT') throw error; }
  }
  throw new Error('Required binary missing');
}

async function sourceRecord(upstream) {
  const files = ['probe.mjs', 'prepare-vectors.py', 'src/HashProbe.sol', 'package.json', 'package-lock.json', 'vectors.json', 'upstream.json', ...upstream.files.map(file => file.path)];
  const records = [];
  for (const path of files) {
    const data = await readFile(join(root, path));
    const sha256 = hash(data);
    const pinned = upstream.files.find(file => file.path === path);
    if (pinned) {
      assert.equal(data.length, pinned.bytes);
      assert.equal(sha256, pinned.sha256);
      assert.equal(createHash('sha1').update(`blob ${data.length}\0`).update(data).digest('hex'), pinned.gitBlobSha);
    }
    records.push({ path, bytes: data.length, sha256 });
  }
  return records;
}

function oracle(algorithm, input, length, openssl) {
  const noble = algorithm === 'sha512' ? sha512(input) : shake256(input, { dkLen: length });
  const args = ['dgst', '-provider', 'default', `-${algorithm}`, '-binary'];
  if (algorithm === 'shake256') args.push('-xoflen', String(length));
  const independent = native(openssl, args, input);
  assert.equal(independent.length, length);
  assert.equal(hexlify(noble), hexlify(independent), 'Independent hash oracles disagree');
  return hexlify(noble);
}

function casesFrom(vectors, openssl) {
  assert.equal(vectors.version, 1);
  assert.equal(vectors.cases.length, 27);
  const cases = vectors.cases.map(item => {
    assert(/^[a-zA-Z0-9-]+$/.test(item.name));
    assert(['sha512', 'shake256'].includes(item.algorithm));
    assert(/^(?:[0-9a-f]{2})*$/.test(item.inputHex));
    assert(/^(?:[0-9a-f]{2})+$/.test(item.outputHex));
    assert(Number.isInteger(item.outputBytes) && item.outputBytes > 0 && item.outputBytes <= 273);
    const input = Buffer.from(item.inputHex, 'hex');
    assert(input.length <= 2048);
    assert.equal(oracle(item.algorithm, input, item.outputBytes, openssl), `0x${item.outputHex}`);
    return { name: item.name, algorithm: item.algorithm, origin: 'NIST CAVP', inputHex: hexlify(input), outputBytes: item.outputBytes, expected: [`0x${item.outputHex}`] };
  });
  const ramp = length => Uint8Array.from({ length }, (_, index) => index % 256);
  const add = (algorithm, input, length, name) => cases.push({ name, algorithm, origin: 'deterministic byte pattern', inputHex: hexlify(input), outputBytes: length, expected: [oracle(algorithm, input, length, openssl)] });
  for (const length of [0, 1, 31, 32, 33, 64, 110, 111, 112, 113, 116, 127, 128, 129, 198, 239, 240, 241, 256, 558, 1024, 1374]) {
    add('sha512', ramp(length), 64, `sha512-ramp-${length}`);
  }
  for (const length of [0, 1, 32, 64, 80, 104, 128, 135, 136, 137, 256, 464, 1024, 1280]) {
    for (const output of [24, 39]) add('shake256', ramp(length), output, `shake256-ramp-${length}-out-${output}`);
  }
  for (const length of [7, 8, 9, 135, 136, 137, 272, 273]) {
    add('shake256', ramp(32), length, `shake256-squeeze-${length}`);
  }
  for (const length of [32, 128]) {
    add('sha512', ramp(length).reverse(), 64, `sha512-reversed-${length}`);
    add('shake256', ramp(length).reverse(), 39, `shake256-reversed-${length}`);
  }
  for (const length of [33, 137, 241]) {
    const input = ramp(length);
    const first = oracle('sha512', input, 64, openssl);
    const second = oracle('sha512', getBytes(first), 64, openssl);
    cases.push({ name: `sha512-composition-${length}`, algorithm: 'composeSha512', origin: 'consecutive calls, dirty unused input padding and live-memory sentinel', inputHex: hexlify(input), outputBytes: 192, expected: [first, second, keccak256(input), keccak256(AbiCoder.defaultAbiCoder().encode(['bytes'], [input]))] });
  }
  assert.equal(new Set(cases.map(item => item.name)).size, cases.length);
  return cases;
}

function calldataCost(data) {
  const contents = getBytes(data);
  const zeroBytes = contents.reduce((sum, byte) => sum + Number(byte === 0), 0);
  return { bytes: contents.length, zeroBytes, nonzeroBytes: contents.length - zeroBytes, intrinsicGas: 21_000 + zeroBytes * 4 + (contents.length - zeroBytes) * 16 };
}

async function portAvailable() {
  const server = createServer();
  server.listen(0, '127.0.0.1');
  await once(server, 'listening');
  const { port } = server.address();
  await new Promise((resolve, reject) => server.close(error => error ? reject(error) : resolve()));
  return port;
}

async function stop(node) {
  if (!node?.pid || node.exitCode !== null || node.signalCode !== null) return;
  const exited = once(node, 'exit');
  const timeout = setTimeout(() => node.kill('SIGKILL'), 2000);
  timeout.unref();
  node.kill('SIGTERM');
  try { await exited; } finally { clearTimeout(timeout); }
}

async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: 'string', default: 'anvil' }, openssl: { type: 'string', default: 'openssl' },
    out: { type: 'string', default: join(root, 'reports/primitives.json') },
  } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists'); }
  catch (error) { if (error.code !== 'ENOENT') throw error; }
  const upstream = JSON.parse(await readFile(join(root, 'upstream.json'), 'utf8'));
  assert.equal(upstream.modified, false);
  const sources = await sourceRecord(upstream);
  const openssl = await binaryPath(values.openssl);
  const opensslVersion = native(openssl, ['version']).toString().trim();
  assert(/^OpenSSL 3\.[0-9]+\.[0-9]+ [0-9A-Za-z ():.+-]+$/.test(opensslVersion));
  const opensslSha256 = hash(await readFile(openssl));
  const anvil = await binaryPath(values.anvil);
  const anvilVersion = native(anvil, ['--version']).toString().trim();
  assert(/^anvil Version: 1\.5\.1-v1\.5\.1\n/.test(anvilVersion), 'The retained profile requires Anvil 1.5.1');
  const anvilSha256 = hash(await readFile(anvil));
  const dependencies = [];
  for (const dependency of ['@noble/hashes', 'ethers', 'solc']) {
    const path = `node_modules/${dependency}/package.json`;
    const data = await readFile(join(root, path));
    const { version } = JSON.parse(data);
    dependencies.push({ package: dependency, version, packageSha256: hash(data) });
  }
  assert.deepEqual(dependencies.map(item => item.version), ['2.4.0', '6.17.0', '0.8.28']);
  const compilerBinarySha256 = hash(await readFile(join(root, 'node_modules/solc/soljson.js')));
  const nobleSource = [];
  for (const path of ['sha2.js', '_md.js', '_u64.js', 'sha3.js', 'utils.js']) {
    nobleSource.push({ path, sha256: hash(await readFile(join(root, 'node_modules/@noble/hashes', path))) });
  }
  phase = 'independent-oracles';
  const vectors = JSON.parse(await readFile(join(root, 'vectors.json'), 'utf8'));
  const cases = casesFrom(vectors, openssl);
  phase = 'compilation';
  const compiledSources = {};
  for (const item of sources.filter(item => item.path.endsWith('.sol'))) {
    compiledSources[item.path] = { content: await readFile(join(root, item.path), 'utf8') };
  }
  const contracts = {}, compilation = [], compilerWarnings = [];
  for (const name of ['Sha512Probe', 'Shake256Probe', 'Sha512CompositionProbe']) {
    const settings = { ...compilerSettings, viaIR: name === 'Shake256Probe',
      outputSelection: { 'src/HashProbe.sol': { [name]: ['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object'] } } };
    const input = { language: 'Solidity', sources: compiledSources, settings };
    const compiled = JSON.parse(solc.compile(JSON.stringify(input)));
    assert.equal(compiled.errors?.filter(error => error.severity === 'error').length ?? 0, 0, `Compilation failed: ${name}`);
    const artifact = compiled.contracts['src/HashProbe.sol'][name];
    const bytecode = `0x${artifact.evm.bytecode.object}`;
    const runtime = `0x${artifact.evm.deployedBytecode.object}`;
    assert(getBytes(bytecode).length <= 49_152 && getBytes(runtime).length <= 24_576);
    contracts[name] = { bytecode, runtime, iface: new Interface(artifact.abi) };
    compilation.push({ name, standardInputSha256: hash(JSON.stringify(input)), settings });
    compilerWarnings.push(...(compiled.errors?.filter(error => error.severity === 'warning')
      .map(error => ({ name, code: error.errorCode, source: error.sourceLocation?.file })) ?? []));
  }
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-pq-primitives-'));
  let node, provider;
  try {
    phase = 'isolated-node';
    const port = await portAvailable();
    const endpoint = `http://127.0.0.1:${port}`;
    node = spawn(anvil, ['--host', '127.0.0.1', '--port', String(port), '--chain-id', String(chainId), '--hardfork', 'cancun', '--gas-limit', '30000000', '--base-fee', String(gasPrice), '--gas-price', String(gasPrice), '--no-priority-fee', '--accounts', '0', '--silent'], { cwd: temporary, env: nativeEnv, stdio: ['ignore', 'ignore', 'ignore'] });
    let spawnError, ready = false;
    node.on('error', error => { spawnError = error; });
    for (let attempt = 0; attempt < 100; attempt++) {
      if (spawnError) throw new Error('Anvil startup failed');
      assert.equal(node.exitCode, null);
      try {
        const reply = await fetch(endpoint, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'eth_chainId', params: [] }), signal: AbortSignal.timeout(500) });
        const result = await reply.json();
        assert.equal(BigInt(result.result), chainId);
        ready = true;
        break;
      } catch (error) {
        if (error.code === 'ERR_ASSERTION') throw error;
        await delay(100);
      }
    }
    assert(ready, 'Anvil did not become ready');
    provider = new JsonRpcProvider(endpoint, undefined, { batchMaxCount: 1, cacheTimeout: -1 });
    provider.pollingInterval = 50;
    const nodeInfo = await provider.send('anvil_nodeInfo', []);
    assert.equal(nodeInfo.hardFork, 'Cancun');
    assert.equal(nodeInfo.environment.chainId, Number(chainId));
    assert.equal(nodeInfo.forkConfig.forkUrl, null);
    const wallet = Wallet.createRandom().connect(provider);
    await provider.send('anvil_setBalance', [wallet.address, toQuantity(parseEther('100'))]);

    async function mined(to, data, limit = gasLimit) {
      assert.equal(BigInt(await provider.send('eth_chainId', [])), chainId);
      const nonce = Number(BigInt(await provider.send('eth_getTransactionCount', [wallet.address, 'pending'])));
      const transaction = await wallet.sendTransaction({ to, data, value: 0n, gasLimit: limit, gasPrice, type: 0, chainId, nonce });
      for (let attempt = 0; attempt < 100; attempt++) {
        const receipt = await provider.send('eth_getTransactionReceipt', [transaction.hash]);
        if (!receipt) { await delay(50); continue; }
        assert.equal(BigInt(receipt.status), 1n);
        assert(BigInt(receipt.gasUsed) <= limit);
        assert.equal(receipt.from.toLowerCase(), wallet.address.toLowerCase());
        assert.equal(receipt.to?.toLowerCase() ?? null, to?.toLowerCase() ?? null);
        const block = await provider.send('eth_getBlockByNumber', [receipt.blockNumber, false]);
        assert.equal(block.hash, receipt.blockHash);
        const retained = await provider.send('eth_getTransactionByHash', [transaction.hash]);
        assert.equal(retained.input, data.toLowerCase());
        assert.equal(BigInt(retained.gas), limit);
        assert.equal(BigInt(retained.nonce), BigInt(nonce));
        return { receipt, evidence: { transactionHash: transaction.hash, blockHash: receipt.blockHash, blockNumber: Number(BigInt(receipt.blockNumber)), status: 1, gasUsed: Number(BigInt(receipt.gasUsed)), signedGasLimit: Number(limit) } };
      }
      throw new Error('Local receipt timeout');
    }

    phase = 'cancun-calibration';
    const calibrated = await mined(ZeroAddress, `0x${'01'.repeat(1024)}`, 100_000n);
    assert.equal(calibrated.evidence.gasUsed, 37_384, 'Incorrect Cancun calldata charging');
    phase = 'deployment';
    const builds = [];
    for (const [name, contract] of Object.entries(contracts)) {
      const deployed = await mined(null, contract.bytecode);
      contract.address = deployed.receipt.contractAddress;
      assert.equal(await provider.send('eth_getCode', [contract.address, 'latest']), contract.runtime);
      builds.push({ name, creationBytes: getBytes(contract.bytecode).length, runtimeBytes: getBytes(contract.runtime).length, creationCodeHash: keccak256(contract.bytecode), runtimeCodeHash: keccak256(contract.runtime), deployment: deployed.evidence });
    }
    const encoded = cases.map(item => {
      const contract = contracts[item.algorithm === 'shake256' ? 'Shake256Probe' : item.algorithm === 'composeSha512' ? 'Sha512CompositionProbe' : 'Sha512Probe'];
      return { ...item, contract, calldata: contract.iface.encodeFunctionData(item.algorithm, item.algorithm === 'shake256' ? [item.inputHex, item.outputBytes] : [item.inputHex]) };
    });
    phase = 'evm-correctness';
    for (const item of encoded) {
      const result = await provider.send('eth_call', [{ to: item.contract.address, data: item.calldata, gas: toQuantity(gasLimit) }, 'latest']);
      assert.deepEqual(Array.from(item.contract.iface.decodeFunctionResult(item.algorithm, result)), item.expected, item.name);
    }
    phase = 'mined-gas';
    const results = [];
    for (const item of encoded) {
      const { evidence } = await mined(item.contract.address, item.calldata);
      const trace = await provider.send('debug_traceTransaction', [evidence.transactionHash, { tracer: 'callTracer' }]);
      assert(!trace.error && !trace.revertReason);
      assert.equal(BigInt(trace.gasUsed), BigInt(evidence.gasUsed));
      assert.deepEqual(Array.from(item.contract.iface.decodeFunctionResult(item.algorithm, trace.output)), item.expected, item.name);
      const calldata = calldataCost(item.calldata);
      results.push({ name: item.name, algorithm: item.algorithm, origin: item.origin, inputHex: item.inputHex, inputBytes: getBytes(item.inputHex).length, outputBytes: item.outputBytes, expected: item.expected, checks: { noble: true, openssl: true, evmCall: true, minedTrace: true }, calldata, ...evidence, executionGas: evidence.gasUsed - calldata.intrinsicGas });
    }
    phase = 'source-integrity';
    assert.deepEqual(await sourceRecord(upstream), sources);
    assert.equal(hash(await readFile(openssl)), opensslSha256);
    assert.equal(hash(await readFile(anvil)), anvilSha256);
    assert.equal(hash(await readFile(join(root, 'node_modules/solc/soljson.js'))), compilerBinarySha256);
    for (const item of nobleSource) assert.equal(hash(await readFile(join(root, 'node_modules/@noble/hashes', item.path))), item.sha256);
    const report = {
      version: 1, recordedAt: new Date().toISOString(), environment: 'isolated local Anvil; no public-chain broadcast',
      profile: { chainId: Number(chainId), hardfork: 'Cancun', node: 'Anvil 1.5.1', anvilSha256, forked: false, blockGasLimit: 30_000_000, gasPriceWei: gasPrice.toString(), transactionType: 0, fixedCallGasLimit: Number(gasLimit), calibration: { inputBytes: 1024, allBytesNonzero: true, expectedGasUsed: 37_384, ...calibrated.evidence } },
      sources, upstream,
      compiler: { version: solc.version(), binarySha256: compilerBinarySha256, compilation },
      dependencies, nobleSource,
      openssl: { version: opensslVersion, binarySha256: opensslSha256, provider: 'default', configuration: 'OPENSSL_CONF=/dev/null; fixed locale; no inherited provider configuration' },
      builds, compilerWarnings,
      correctness: { officialCases: 27, syntheticCases: results.length - 27, totalCases: results.length, allIndependentOraclesAgree: true, allEvmCallsAgree: true, allMinedOutputsAgree: true, upstreamUnchanged: true },
      vectors: { sha256: hash(await readFile(join(root, 'vectors.json'))), archives: vectors.archives, files: vectors.files },
      results,
      limitations: [
        'Unaudited primitive experiments, not an SLH-DSA verifier or a security certification.',
        'Receipt gas is measured on an isolated Cancun EVM. It is not a public-chain fee estimate.',
        'Execution gas subtracts calldata intrinsic gas but includes ABI decoding, bounds checks, dispatch, memory allocation and result encoding.',
        'One-shot hashing includes complete prefixes. SLH implementations can cache prefix states; these figures must not be extrapolated to full-signature verification.',
        'Selected official known-answer cases and synthetic boundaries are not exhaustive CAVP validation.',
        'No timing, memory high-water mark, cold/warm storage comparison, adversarial verifier envelope or production audit is claimed.',
        'The wrapper exposes SHA-512 and fixed-rate SHAKE256 only, with bounded input and output lengths. Generic sponge rates and other upstream APIs are outside scope.',
      ],
    };
    phase = 'retained-report';
    await mkdir(dirname(output), { recursive: true });
    const data = `${JSON.stringify(report, null, 2)}\n`;
    await writeFile(output, data, { flag: 'wx', mode: 0o644 });
    console.log(JSON.stringify({ cases: results.length, officialCases: 27, runtimeBytes: builds.map(build => ({ name: build.name, bytes: build.runtimeBytes })), reportSha256: hash(data) }));
  } finally {
    provider?.destroy();
    await stop(node);
    await rm(temporary, { recursive: true, force: true });
  }
}

main().catch(() => {
  console.error(`Primitive probe failed during ${phase}; no successful report was retained.`);
  process.exitCode = 1;
});
