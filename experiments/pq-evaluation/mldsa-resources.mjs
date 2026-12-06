import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { once } from 'node:events';
import { lstat, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { createSigner, EXPANDED_KEY_BYTES, SIGNATURE_BYTES } from '../pq-agent/sdk/signer.mjs';
import { sourceRecord } from '../pq-agent/sdk/provenance.mjs';
import { compilerProfile, HELPER_HASH } from '../pq-agent/scripts/deploy.mjs';
import { expectedAccountRuntime, expectedVerifierRuntime } from '../pq-agent/sdk/account-verification.mjs';

const requireAgent = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { Contract, ContractFactory, JsonRpcProvider, Wallet, ZeroAddress, concat, getBytes, hexlify, id, keccak256, parseEther, toBeHex, toQuantity } = requireAgent('ethers');
const directory = fileURLToPath(new URL('./', import.meta.url));
const agentRoot = fileURLToPath(new URL('../pq-agent/', import.meta.url));
const chainId = 31337n;
const gasLimit = 8_000_000n;
const deploymentGasLimit = 20_000_000n;
const gasPrice = 1_000_000_000n;
const hash = value => createHash('sha256').update(value).digest('hex');
const bytes = value => getBytes(value).length;
const command = (program, args, cwd = agentRoot) => execFileSync(program, args, { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();

async function unusedPort() {
  const server = createServer();
  server.listen(0, '127.0.0.1');
  await once(server, 'listening');
  const { port } = server.address();
  await new Promise((resolve, reject) => server.close(error => error ? reject(error) : resolve()));
  return port;
}

function mutation(value, position) {
  const changed = getBytes(value);
  changed[position] ^= 1;
  return hexlify(changed);
}

function calldataCost(data) {
  const contents = getBytes(data);
  const zeroBytes = contents.reduce((sum, byte) => sum + Number(byte === 0), 0);
  return { bytes: contents.length, zeroBytes, nonzeroBytes: contents.length - zeroBytes, intrinsicGas: 21_000 + zeroBytes * 4 + (contents.length - zeroBytes) * 16 };
}

function callCount(trace, address) {
  return Number(trace.to?.toLowerCase() === address.toLowerCase())
    + (trace.calls ?? []).reduce((sum, child) => sum + callCount(child, address), 0);
}

function exhaustedCalls(trace) {
  return Number(/out of gas/i.test(trace.error ?? ''))
    + (trace.calls ?? []).reduce((sum, child) => sum + exhaustedCalls(child), 0);
}

function revertName(output, interfaces) {
  if (!output || output === '0x') return null;
  for (const iface of interfaces) {
    try {
      const error = iface.parseError(output);
      if (error) return error.name;
    } catch (error) {
      if (!['INVALID_ARGUMENT', 'BUFFER_OVERRUN'].includes(error.code)) throw error;
    }
  }
  return output.slice(0, 10);
}

async function stop(node) {
  if (!node.pid || node.exitCode !== null || node.signalCode !== null) return;
  const exited = once(node, 'exit');
  const timeout = setTimeout(() => node.kill('SIGKILL'), 2000);
  timeout.unref();
  node.kill('SIGTERM');
  try { await exited; } finally { clearTimeout(timeout); }
}

async function main() {
  const { values } = parseArgs({ options: { anvil: { type: 'string', default: 'anvil' }, out: { type: 'string', default: join(directory, 'reports/mldsa-resources.json') } } });
  const output = resolve(values.out);
  try {
    await lstat(output);
    throw new Error('Output report already exists; choose --out NEW_FILE');
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
  const anvil = await realpath(command('which', [values.anvil]));
  const anvilSha256 = hash(await readFile(anvil));
  const source = await sourceRecord();
  assert.equal(source.dirty, false, 'The frozen prototype source must be clean');
  const harnessSha256 = hash(await readFile(new URL(import.meta.url)));
  const dependencyPaths = ['lib/ethdilithium', 'lib/ethdilithium/lib/InterfaceVerifier', 'lib/ethdilithium/lib/sstore2', 'lib/forge-std', 'lib/openzeppelin-contracts', 'lib/brainchain'];
  const dependencies = dependencyPaths.map(path => {
    command('git', ['-C', path, 'diff', '--quiet', 'HEAD', '--']);
    assert.equal(command('git', ['-C', path, 'ls-files', '--others', '--exclude-standard']), '', `Untracked dependency source: ${path}`);
    return { path, revision: command('git', ['-C', path, 'rev-parse', 'HEAD']) };
  });
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-mldsa-resources-'));
  let node, provider, owner, session, other;
  try {
    command('forge', ['build', 'src/PQVerifier.sol', 'src/PQAgentAccount.sol', 'test/fixtures/RehearsalContracts.sol', '--root', agentRoot, '--out', join(temporary, 'out'), '--cache-path', join(temporary, 'cache'), '--offline']);
    const artifact = async (name, sourceName = name) => JSON.parse(await readFile(join(temporary, 'out', `${sourceName}.sol`, `${name}.json`), 'utf8'));
    const verifierArtifact = await artifact('PQVerifier');
    const verifierBase = await artifact('ZKNOX_dilithium65');
    const accountArtifact = await artifact('PQAgentAccount');
    const compiledSources = {};
    const compiler = compilerProfile(verifierArtifact);
    assert.deepEqual(compilerProfile(accountArtifact), compiler);
    const port = await unusedPort();
    const endpoint = `http://127.0.0.1:${port}`;
    node = spawn(anvil, ['--host', '127.0.0.1', '--port', String(port), '--chain-id', String(chainId), '--hardfork', 'cancun', '--gas-limit', '30000000', '--base-fee', String(gasPrice), '--gas-price', String(gasPrice), '--no-priority-fee', '--accounts', '0', '--silent'], { cwd: temporary, stdio: ['ignore', 'ignore', 'ignore'] });
    let spawnError;
    node.on('error', error => { spawnError = error; });
    let ready = false;
    for (let attempt = 0; attempt < 100; attempt++) {
      if (spawnError) throw spawnError;
      assert.equal(node.exitCode, null, 'Anvil exited during startup');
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
    assert.equal(nodeInfo.forkConfig.forkUrl, null, 'Forked nodes are not allowed');
    const wallet = Wallet.createRandom().connect(provider);
    await provider.send('anvil_setBalance', [wallet.address, toQuantity(parseEther('100'))]);
    owner = createSigner(); session = createSigner(); other = createSigner();

    async function mined(to, data, limit = gasLimit) {
      assert.equal(BigInt(await provider.send('eth_chainId', [])), chainId);
      const nonce = Number(BigInt(await provider.send('eth_getTransactionCount', [wallet.address, 'pending'])));
      const tx = await wallet.sendTransaction({ to, data, value: 0n, gasLimit: limit, gasPrice, type: 0, chainId, nonce });
      for (let attempt = 0; attempt < 100; attempt++) {
        const receipt = await provider.send('eth_getTransactionReceipt', [tx.hash]);
        if (receipt) return receipt;
        await delay(20);
      }
      throw new Error('Local transaction was not mined');
    }

    const calibration = await mined(Wallet.createRandom().address, '0x' + 'ab'.repeat(1024), 100_000n);
    assert.equal(calibration.status, '0x1');
    assert.equal(BigInt(calibration.gasUsed), 37_384n, 'Anvil Cancun calldata calibration failed; select a compatible binary using --anvil PATH. No report accepted');

    const deployments = [];
    async function deploy(name, args, sourceName = name) {
      const compiled = await artifact(name, sourceName);
      assert.deepEqual(compilerProfile(compiled), compiler);
      Object.assign(compiledSources, compiled.metadata.sources);
      const init = await new ContractFactory(compiled.abi, compiled.bytecode.object).getDeployTransaction(...args);
      const receipt = await mined(null, init.data, deploymentGasLimit);
      assert.equal(receipt.status, '0x1', `${name} deployment failed`);
      const runtime = await provider.getCode(receipt.contractAddress);
      assert.notEqual(runtime, '0x');
      deployments.push({ name, address: receipt.contractAddress, initCodeHash: keccak256(init.data), runtimeCodeHash: keccak256(runtime), gasUsed: String(BigInt(receipt.gasUsed)) });
      return new Contract(receipt.contractAddress, compiled.abi, provider);
    }

    const helperBytes = '0x' + (await readFile(join(agentRoot, 'lib/ethdilithium/test/f1600_170.hex'), 'utf8')).trim();
    assert.equal(keccak256(helperBytes), HELPER_HASH);
    const helperInit = concat(['0x61', toBeHex(bytes(helperBytes), 2), '0x8061000b5f395ff3', helperBytes]);
    const helperReceipt = await mined(null, helperInit, deploymentGasLimit);
    assert.equal(helperReceipt.status, '0x1');
    const helper = helperReceipt.contractAddress;
    assert.equal(keccak256(await provider.getCode(helper)), HELPER_HASH);
    deployments.push({ name: 'Keccak helper', address: helper, initCodeHash: keccak256(helperInit), runtimeCodeHash: HELPER_HASH, gasUsed: String(BigInt(helperReceipt.gasUsed)) });
    const verifier = await deploy('PQVerifier', [helper]);
    assert.equal(await provider.getCode(verifier.target), expectedVerifierRuntime(verifierArtifact, helper, verifierBase.ast));
    const token = await deploy('RehearsalToken', [], 'RehearsalContracts');
    const decisions = await deploy('DecisionLog', [wallet.address, wallet.address]);
    const models = await deploy('ModelRegistry', [wallet.address]);
    const unit = 1_000_000n;
    const board = await deploy('TaskBoard', [token.target, decisions.target, models.target, ZeroAddress, wallet.address, wallet.address, [8000, 8000, 8000, 60, 604800, 300, 300, 300, unit]]);
    const account = await deploy('PQAgentAccount', [verifier.target, board.target, owner.keyHash]);
    assert.equal(await provider.getCode(account.target), expectedAccountRuntime(accountArtifact, { verifier: verifier.target, verifierCodeHash: keccak256(await provider.getCode(verifier.target)), board: board.target, token: token.target, ownerKeyHash: owner.keyHash }));
    assert.equal((await mined(token.target, token.interface.encodeFunctionData('mint', [account.target, 100n * unit]))).status, '0x1');
    const now = BigInt((await provider.getBlock('latest')).timestamp);
    const expiry = now + 86400n;
    const grant = { keyHash: session.keyHash, perPostCap: 10n * unit, totalCap: 25n * unit, validAfter: now, validUntil: expiry };
    const grantId = await account.authorizeDigest(grant, 0n, expiry);
    assert.equal((await mined(account.target, account.interface.encodeFunctionData('authorize', [grant, 0n, expiry, owner.expandedKey, owner.sign(grantId)]))).status, '0x1');

    const post = [grantId, 10n * unit, now + 3600n, id('Synthetic local resource probe'), 'urn:brainchain:local-resource-probe', 0n, expiry];
    const digest = await account.postDigest(...post);
    const signature = session.sign(digest);
    const key = session.expandedKey;
    assert.equal(bytes(key), EXPANDED_KEY_BYTES);
    assert.equal(bytes(signature), SIGNATURE_BYTES);
    const changedChallenge = mutation(signature, 0);
    const randomSignature = hexlify(randomBytes(SIGNATURE_BYTES));
    const largeSignature = hexlify(randomBytes(256 * 1024));
    const largeKey = hexlify(randomBytes(256 * 1024));
    const cases = [];
    const hashInterface = 'verify(bytes,bytes32,bytes)';
    const messageInterface = 'verify(bytes,bytes,bytes,bytes)';
    function direct(name, candidateKey, candidateSignature, expected, message = digest, extended = false) {
      const method = extended ? messageInterface : hashInterface;
      const args = extended ? [candidateKey, message, candidateSignature, '0x'] : [candidateKey, message, candidateSignature];
      cases.push({ name, layer: 'direct-verifier', method, keyBytes: bytes(candidateKey), signatureBytes: bytes(candidateSignature), messageBytes: bytes(message), to: verifier.target, data: verifier.interface.encodeFunctionData(method, args), expected });
    }
    function accountCase(name, candidateKey, candidateSignature, expected, changes = {}) {
      const parameters = [...post];
      for (const [index, value] of Object.entries(changes)) parameters[Number(index)] = value;
      cases.push({ name, layer: 'account', keyBytes: bytes(candidateKey), signatureBytes: bytes(candidateSignature), briefUriBytes: Buffer.byteLength(parameters[4]), to: account.target, data: account.interface.encodeFunctionData('postTask', [...parameters, candidateKey, candidateSignature]), expected });
    }

    direct('valid signature', key, signature, 'accept');
    direct('empty signature', key, '0x', 'reject');
    direct('classical-sized signature', key, hexlify(randomBytes(65)), 'reject');
    direct('signature truncated by one byte', key, signature.slice(0, -2), 'reject');
    direct('signature extended by one byte', key, signature + '00', 'reject');
    direct('changed challenge, otherwise valid encoding', key, changedChallenge, 'reject');
    direct('exact-length random signature', key, randomSignature, 'reject');
    direct('exact-length zero signature', key, hexlify(new Uint8Array(SIGNATURE_BYTES)), 'reject');
    const badHints = getBytes(signature); badHints[badHints.length - 1] = 255;
    direct('malformed hint count', key, hexlify(badHints), 'reject');
    direct('different well-formed expanded key', other.expandedKey, signature, 'reject');
    direct('key truncated by one byte', key.slice(0, -2), signature, 'reject');
    direct('key extended by one byte', key + '00', signature, 'reject');
    direct('exact-length zero key', hexlify(new Uint8Array(EXPANDED_KEY_BYTES)), signature, 'reject');
    direct('256 KiB signature', key, largeSignature, 'reject');
    direct('256 KiB key', largeKey, signature, 'reject');
    for (const size of [32 * 1024, 64 * 1024, 128 * 1024]) {
      direct(`${size / 1024} KiB altered message`, key, signature, 'reject-or-gas-limit', hexlify(randomBytes(size)), true);
    }
    accountCase('valid delegated task', key, signature, 'accept');
    accountCase('empty signature precheck', key, '0x', 'BadSignature');
    accountCase('signature truncated by one byte precheck', key, signature.slice(0, -2), 'BadSignature');
    accountCase('signature extended by one byte precheck', key, signature + '00', 'BadSignature');
    accountCase('exact-length changed challenge', key, changedChallenge, 'BadSignature');
    accountCase('exact-length random signature', key, randomSignature, 'BadSignature');
    accountCase('different key precheck', other.expandedKey, signature, 'BadKey');
    accountCase('key truncated by one byte precheck', key.slice(0, -2), signature, 'BadKey');
    accountCase('key extended by one byte precheck', key + '00', signature, 'BadKey');
    accountCase('256 KiB signature precheck', key, largeSignature, 'BadSignature');
    accountCase('256 KiB key precheck', largeKey, signature, 'BadKey');
    accountCase('altered brief hash', key, signature, 'BadSignature', { 3: id('Different local probe brief') });
    accountCase('128 KiB altered brief URI', key, signature, 'BadSignature', { 4: 'x'.repeat(128 * 1024) });
    accountCase('per-post cap policy failure', key, signature, 'CapExceeded', { 1: 11n * unit });
    accountCase('nonce policy failure', key, signature, 'BadNonce', { 5: 1n });
    accountCase('expiry policy failure', key, signature, 'Expired', { 6: now - 1n });

    const measurements = [];
    for (const test of cases) {
      const snapshot = await provider.send('evm_snapshot', []);
      try {
        const calldata = calldataCost(test.data);
        assert(BigInt(calldata.intrinsicGas) < gasLimit, 'Input exceeds the explicit transaction gas cap before execution');
        const receipt = await mined(test.to, test.data);
        const transaction = await provider.send('eth_getTransactionByHash', [receipt.transactionHash]);
        assert.equal(BigInt(transaction.gas), gasLimit, 'Mined transaction does not carry the requested gas cap');
        assert(BigInt(receipt.gasUsed) <= gasLimit, 'Receipt exceeds the transaction gas cap');
        const trace = await provider.send('debug_traceTransaction', [receipt.transactionHash, { tracer: 'callTracer' }]);
        assert.equal(trace.to.toLowerCase(), test.to.toLowerCase());
        assert.equal(trace.input.toLowerCase(), test.data.toLowerCase());
        assert.equal(BigInt(trace.gasUsed), BigInt(receipt.gasUsed), 'Trace and receipt gas differ');
        const status = Number(BigInt(receipt.status));
        const output = trace.output ?? '0x';
        const error = status === 0 ? revertName(output, [account.interface, verifier.interface]) : null;
        const outOfGasCalls = exhaustedCalls(trace);
        const exhausted = status === 0 && outOfGasCalls > 0;
        let accepted = status === 1;
        let returnValue = null;
        if (status === 1 && test.layer === 'direct-verifier') {
          returnValue = verifier.interface.decodeFunctionResult(test.method, output)[0];
          accepted = returnValue === true || returnValue === verifier.interface.getFunction(hashInterface).selector;
        }
        assert.equal(accepted, test.expected === 'accept', `Unexpected authorization result: ${test.name}`);
        if (test.expected !== 'reject-or-gas-limit') assert.equal(exhausted, false, `Unexpected gas exhaustion: ${test.name}`);
        if (test.layer === 'account' && test.expected !== 'accept') assert.equal(error, test.expected, `Unexpected account error: ${test.name}`);
        const verifierCalls = callCount(trace, verifier.target);
        if (test.name.includes('precheck') || test.name.includes('policy failure')) assert.equal(verifierCalls, 0, 'Precheck unexpectedly entered the verifier');
        measurements.push({
          name: test.name, layer: test.layer, interface: test.method ?? 'postTask', expected: test.expected,
          keyBytes: test.keyBytes, signatureBytes: test.signatureBytes, messageBytes: test.messageBytes ?? 32,
          briefUriBytes: test.briefUriBytes ?? null, calldata, calldataKeccak256: keccak256(test.data),
          gasLimit: String(gasLimit), gasUsed: String(BigInt(receipt.gasUsed)),
          executionGasNetOfRefunds: String(BigInt(receipt.gasUsed) - BigInt(calldata.intrinsicGas)),
          transactionStatus: status, accepted, returnValue, error, traceError: trace.error ?? null,
          gasLimitExhausted: exhausted, outOfGasCalls, verifierCalls, helperCalls: callCount(trace, helper),
          transactionHash: receipt.transactionHash, blockNumber: Number(BigInt(receipt.blockNumber)),
        });
        console.log(`${test.layer}: ${test.name}: ${BigInt(receipt.gasUsed)} gas, ${accepted ? 'accepted' : exhausted ? 'gas limit' : 'rejected'}`);
      } finally {
        assert.equal(await provider.send('evm_revert', [snapshot]), true, 'Failed to restore the isolated measurement state');
      }
    }
    assert.equal(measurements.length, 34);
    const after = await sourceRecord();
    assert.equal(after.sha256, source.sha256, 'Prototype source changed during measurement');
    assert.equal(after.dirty, false);
    assert.equal(hash(await readFile(new URL(import.meta.url))), harnessSha256, 'Measurement script changed during execution');
    assert.equal(hash(await readFile(anvil)), anvilSha256, 'Anvil binary changed during measurement');
    for (const dependency of dependencies) {
      assert.equal(command('git', ['-C', dependency.path, 'rev-parse', 'HEAD']), dependency.revision);
      command('git', ['-C', dependency.path, 'diff', '--quiet', 'HEAD', '--']);
    }
    const report = {
      schema: 'brainchain.pq-mldsa-resources.v1', recordedAt: new Date().toISOString(), localOnly: true,
      execution: { chainId: String(chainId), hardfork: nodeInfo.hardFork, endpoint: 'ephemeral 127.0.0.1 listener only', anvil: command(anvil, ['--version']), anvilSha256, forge: command('forge', ['--version']), node: process.version, transactionGasLimit: String(gasLimit), deploymentGasLimit: String(deploymentGasLimit), blockGasLimit: '30000000', isolatedStatePerCase: true, sourceBuildOutputs: 'temporary directory outside the frozen prototype', calibration: { kind: '1024 nonzero calldata bytes sent to an EOA', expectedGas: '37384', actualGas: String(BigInt(calibration.gasUsed)) } },
      provenance: { harnessSha256, prototypeSource: source, repositoryRevisionAtCompletion: after.revision, dependencies, compiler, compiledSources, npmPackageLockSha256: hash(await readFile(join(agentRoot, 'package-lock.json'))), helperRuntimeCodeHash: HELPER_HASH },
      deployments, measurements,
      limitations: [
        'Ephemeral Anvil Cancun measurements, not public-chain transactions, Nitro fees, calldata compression or settlement costs.',
        'Mined receipt gas includes calldata intrinsic gas; executionGasNetOfRefunds subtracts the Cancun 21000 + 4/16-byte intrinsic charge and still reflects transaction refunds.',
        'One fresh generated-key sample per listed input shape; observed maxima are not a proven worst-case bound. Every attempted measurement has an explicit 8000000 gas cap.',
        'Direct-verifier invalid signatures can return a failure value with transaction status 1. accepted records the decoded result; status alone is not authorization.',
        'Call traces distinguish account prechecks from verifier execution. gasLimitExhausted includes out-of-gas in nested calls under EIP-150; this is resource exhaustion, not a decoded signature rejection.',
        'Snapshots intentionally revert each measurement afterward; recorded local transaction hashes are evidence of this run, not persistent chain records.',
        'No operator keys, public RPC, signing-key files, core edits or independent security audit. Existing Keccak helper source-generator provenance gap remains.',
      ],
    };
    await mkdir(dirname(output), { recursive: true });
    await writeFile(output, JSON.stringify(report, null, 2) + '\n', { flag: 'wx', mode: 0o644 });
  } finally {
    owner?.destroy(); session?.destroy(); other?.destroy();
    provider?.destroy();
    if (node) await stop(node);
    await rm(temporary, { recursive: true, force: true });
  }
}

main().catch(error => {
  console.error(error.message.replaceAll(agentRoot, '$PQ_AGENT/'));
  process.exitCode = 1;
});
