import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { lstat, mkdir, mkdtemp, readFile, realpath, rm, stat, writeFile } from 'node:fs/promises';
import { createServer as httpServer } from 'node:http';
import { createRequire } from 'node:module';
import { createServer as tcpServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { sourceRecord } from '../pq-agent/sdk/provenance.mjs';
import { inspectRefunds, originalEvidence } from './inspect.mjs';
import { finalizeRefunds } from './finalize.mjs';

const requireAgent = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { Interface, JsonRpcProvider, Wallet, keccak256, parseEther, toQuantity } = requireAgent('ethers');
const upstream = 'https://rpc.testnet.usebrainchain.com';
const environment = 'isolated local fork; no public-chain broadcast';
const directory = fileURLToPath(new URL('./', import.meta.url));
const agentRoot = fileURLToPath(new URL('../pq-agent/', import.meta.url));
const sha256 = value => createHash('sha256').update(value).digest('hex');
const chainId = 274630n;
const gasPrice = 100_000_000n;
const allowed = new Set([
  'eth_chainId', 'net_version', 'web3_clientVersion', 'eth_blockNumber',
  'eth_getBlockByNumber', 'eth_getBlockByHash', 'eth_getBlockTransactionCountByNumber', 'eth_getBlockTransactionCountByHash',
  'eth_getBalance', 'eth_getCode', 'eth_getStorageAt', 'eth_getTransactionCount', 'eth_getProof',
  'eth_getTransactionByHash', 'eth_getTransactionReceipt', 'eth_getLogs', 'eth_call',
  'eth_gasPrice', 'eth_feeHistory', 'eth_estimateGas',
]);
const command = (program, args) => execFileSync(program, args, { cwd: directory, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
const json = value => JSON.parse(JSON.stringify(value, (_, item) => typeof item === 'bigint' ? item.toString() : item));

async function toolHashes() {
  return Object.fromEntries(await Promise.all(['inspect.mjs', 'inspect.test.mjs', 'finalize.mjs', 'rehearse.mjs'].map(async name => [name, sha256(await readFile(join(directory, name)))])));
}
async function unusedPort() {
  const server = tcpServer(); server.listen(0, '127.0.0.1'); await once(server, 'listening');
  const { port } = server.address(); await new Promise((resolve, reject) => server.close(error => error ? reject(error) : resolve())); return port;
}
async function stop(node) {
  if (!node.pid || node.exitCode !== null || node.signalCode !== null) return;
  const exited = once(node, 'exit'), timer = setTimeout(() => node.kill('SIGKILL'), 2000); timer.unref(); node.kill('SIGTERM');
  try { await exited; } finally { clearTimeout(timer); }
}

async function readonlyProxy() {
  const forwarded = {}, rejected = {};
  const reject = item => {
    const method = typeof item?.method === 'string' ? item.method : '<malformed>';
    rejected[method] = (rejected[method] ?? 0) + 1;
    return { jsonrpc: '2.0', id: item?.id ?? null, error: { code: -32601, message: 'Method blocked by read-only fork proxy' } };
  };
  const proxy = httpServer(async (request, response) => {
    response.setHeader('content-type', 'application/json');
    try {
      assert.equal(request.method, 'POST'); assert.equal(request.url, '/');
      const chunks = []; let size = 0;
      for await (const chunk of request) { size += chunk.length; assert(size <= 1024 * 1024, 'Oversized RPC request'); chunks.push(chunk); }
      const body = JSON.parse(Buffer.concat(chunks).toString('utf8'));
      const batch = Array.isArray(body) ? body : [body]; assert(batch.length > 0 && batch.length <= 50);
      const replies = await Promise.all(batch.map(async item => {
        if (!item || item.jsonrpc !== '2.0' || !Array.isArray(item.params) || !allowed.has(item.method)
          || !['number', 'string'].includes(typeof item.id)) return reject(item);
        forwarded[item.method] = (forwarded[item.method] ?? 0) + 1;
        const reply = await fetch(upstream, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(item), redirect: 'error', signal: AbortSignal.timeout(20000) });
        assert(reply.ok, 'Read-only upstream failed');
        const contents = await reply.text(); assert(Buffer.byteLength(contents) <= 16 * 1024 * 1024, 'Oversized RPC response');
        const result = JSON.parse(contents); assert.equal(result.jsonrpc, '2.0'); assert.equal(result.id, item.id);
        return result;
      }));
      response.end(JSON.stringify(Array.isArray(body) ? replies : replies[0]));
    } catch {
      response.statusCode = 502;
      response.end(JSON.stringify({ jsonrpc: '2.0', id: null, error: { code: -32000, message: 'Read-only proxy request failed' } }));
    }
  });
  proxy.listen(0, '127.0.0.1'); await once(proxy, 'listening');
  const endpoint = `http://127.0.0.1:${proxy.address().port}`;
  return { proxy, endpoint, forwarded, rejected };
}

async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: 'string', default: '/tmp/brainchain-anvil-1.5.1/anvil' },
    out: { type: 'string', default: join(directory, 'reports/rehearsal.json') }, 'fork-block': { type: 'string' },
  } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output already exists; choose --out NEW_FILE'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  if (values['fork-block'] !== undefined) assert(/^[1-9][0-9]*$/.test(values['fork-block']), 'Invalid historical fork block');
  const anvil = await realpath(command('which', [values.anvil]));
  const version = command(anvil, ['--version']);
  assert(version.includes('1.5.1-v1.5.1') && version.includes('b0a9dd9ceda36f63e2326ce530c10e6916f4b8a2'), 'Use calibrated Anvil 1.5.1');
  const binarySha256 = sha256(await readFile(anvil));
  const manifestBytes = await readFile(join(agentRoot, 'reports/deployment.json'));
  const exerciseBytes = await readFile(join(agentRoot, 'reports/exercise.json'));
  const manifest = JSON.parse(manifestBytes), exercise = JSON.parse(exerciseBytes);
  originalEvidence('deployment', manifest); originalEvidence('exercise', exercise);
  assert.deepEqual(exercise.tasks.map(task => task.taskId), ['559', '560']);
  assert.equal(exercise.context.account, '0x67e0BFaFCFf98700D93FD2607d438E02A7e2727C');
  const core = JSON.parse(await readFile(join(agentRoot, 'lib/brainchain/deployments/testnet.json')));
  assert.equal(core.rpc, upstream); assert.equal(core.chainId, Number(chainId));
  const source = await sourceRecord(); assert.equal(source.dirty, false); assert.equal(source.sha256, exercise.prototypeSource.sha256);
  const hashes = await toolHashes();
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-refund-fork-'));
  let node, provider, publicProvider, proxy;
  try {
    proxy = await readonlyProxy();
    publicProvider = new JsonRpcProvider(proxy.endpoint, undefined, { batchMaxCount: 1, cacheTimeout: -1 });
    assert.equal(BigInt(await publicProvider.send('eth_chainId', [])), chainId);
    const tag = values['fork-block'] ? toQuantity(BigInt(values['fork-block'])) : 'latest';
    const fork = await publicProvider.send('eth_getBlockByNumber', [tag, false]);
    assert(fork?.hash && fork?.number && fork?.timestamp, 'No canonical public fork block');
    const forkBlock = String(BigInt(fork.number));
    const deadline = BigInt(exercise.run.deadline);
    assert(BigInt(fork.timestamp) <= deadline, 'Choose a historical fork block before the task deadline');
    for (const method of ['eth_sendRawTransaction', 'eth_sendTransaction', 'eth_sign', 'eth_signTypedData_v4', 'personal_sign', 'anvil_setBalance']) {
      const before = JSON.stringify(proxy.forwarded);
      await assert.rejects(() => publicProvider.send(method, []));
      assert.equal(JSON.stringify(proxy.forwarded), before, 'Blocked method reached upstream');
    }
    const port = await unusedPort(), endpoint = `http://127.0.0.1:${port}`;
    node = spawn(anvil, [
      '--host', '127.0.0.1', '--port', String(port), '--chain-id', String(chainId), '--hardfork', 'cancun',
      '--fork-url', proxy.endpoint, '--fork-block-number', forkBlock, '--no-storage-caching',
      '--gas-limit', '30000000', '--base-fee', String(gasPrice), '--gas-price', String(gasPrice), '--no-priority-fee', '--accounts', '0', '--silent',
    ], { cwd: temporary, stdio: ['ignore', 'ignore', 'ignore'] });
    let spawnError; node.on('error', error => { spawnError = error; });
    let ready = false;
    for (let attempt = 0; attempt < 150; attempt++) {
      if (spawnError) throw spawnError;
      assert.equal(node.exitCode, null, 'Fork node exited during startup');
      try {
        const reply = await fetch(endpoint, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'eth_chainId', params: [] }), signal: AbortSignal.timeout(1000) });
        const result = await reply.json(); assert.equal(BigInt(result.result), chainId); ready = true; break;
      } catch (error) { if (error.code === 'ERR_ASSERTION') throw error; await delay(100); }
    }
    assert(ready, 'Local fork did not become ready');
    provider = new JsonRpcProvider(endpoint, undefined, { batchMaxCount: 1, cacheTimeout: -1 }); provider.pollingInterval = 50;
    const nodeInfo = await provider.send('anvil_nodeInfo', []);
    assert.equal(nodeInfo.hardFork, 'Cancun'); assert.equal(nodeInfo.environment.chainId, Number(chainId));
    assert.equal(nodeInfo.forkConfig.forkUrl, proxy.endpoint, 'Fork bypassed read-only proxy');
    assert.equal((await provider.send('eth_getBlockByNumber', [fork.number, false])).hash, fork.hash, 'Local fork block differs');
    const relayer = Wallet.createRandom().connect(provider), other = Wallet.createRandom().connect(provider);
    for (const wallet of [relayer, other]) await provider.send('anvil_setBalance', [wallet.address, toQuantity(parseEther('1'))]);
    const privateJournal = async label => {
      const path = join(temporary, label); await mkdir(path, { mode: 0o700 });
      assert.equal((await stat(path)).mode & 0o777, 0o700); return join(path, 'journal.json');
    };
    const args = journalPath => ({ provider, manifest, exercise, relayer, journalPath, environment });
    const initial = await inspectRefunds(provider, manifest, exercise);
    assert.equal(initial.plan.phase, 'waiting-for-chain-deadline');
    assert.equal(initial.state.accountBalance, '0');
    const earlyJournal = await privateJournal('early');
    const initialNonce = await provider.send('eth_getTransactionCount', [relayer.address, 'pending']);
    await assert.rejects(() => finalizeRefunds(args(earlyJournal)), /Chain deadline has not passed/);
    await assert.rejects(() => lstat(earlyJournal), { code: 'ENOENT' });
    assert.equal(await provider.send('eth_getTransactionCount', [relayer.address, 'pending']), initialNonce);
    const initialSnapshot = await provider.send('evm_snapshot', []);
    async function warp() {
      await provider.send('evm_setNextBlockTimestamp', [Number(deadline + 1n)]); await provider.send('evm_mine', []);
      const head = await provider.send('eth_getBlockByNumber', ['latest', false]); assert.equal(BigInt(head.timestamp), deadline + 1n);
      return { fromPublicTimestamp: String(BigInt(fork.timestamp)), localTimestamp: String(BigInt(head.timestamp)), localBlock: String(BigInt(head.number)) };
    }
    const timewarp = await warp();
    const boardABI = new Interface(JSON.parse(await readFile(join(agentRoot, 'out/TaskBoard.sol/TaskBoard.json'))).abi);
    const thirdPartyTransactions = [];
    async function finalizeOther(taskId, name) {
      const nonce = Number(BigInt(await provider.send('eth_getTransactionCount', [other.address, 'pending'])));
      const tx = await other.sendTransaction({ chainId, type: 0, gasPrice, gasLimit: 500_000n, nonce, to: exercise.context.board, data: boardABI.encodeFunctionData('finalize', [taskId]), value: 0n });
      for (let attempt = 0; attempt < 100; attempt++) {
        const receipt = await provider.send('eth_getTransactionReceipt', [tx.hash]);
        if (!receipt) { await delay(25); continue; }
        assert.equal(receipt.status, '0x1');
        const refunds = receipt.logs.filter(log => log.address.toLowerCase() === exercise.context.board.toLowerCase()).map(log => boardABI.parseLog(log)).filter(log => log?.name === 'BountyRefunded');
        assert.equal(refunds.length, 1); assert.equal(refunds[0].args.id.toString(), taskId);
        assert.equal(refunds[0].args.poster, exercise.context.account); assert.equal(refunds[0].args.amount, 10_000_000n); assert.equal(refunds[0].args.reason, 0n);
        const evidence = { name, taskId, sender: other.address, transactionHash: tx.hash, blockNumber: String(BigInt(receipt.blockNumber)), blockHash: receipt.blockHash, gasUsed: String(BigInt(receipt.gasUsed)) };
        thirdPartyTransactions.push(evidence); return evidence;
      }
      throw new Error('Local third-party transaction did not mine');
    }
    function finalState(result) {
      assert.equal(result.environment, environment); assert.equal(result.state.accountBalance, '20000000'); assert.equal(result.state.ownerNonce, '3');
      assert.deepEqual(result.state.delegation, { revoked: true, nonce: '2', spent: '20000000' });
      assert(result.state.tasks.every(task => task.status === '7' && task.poster === exercise.context.account));
      assert.equal(result.withdrawal.phase, 'ready-to-withdraw'); assert.equal(result.withdrawal.request.parameters.nonce, '3');
      assert.equal(result.refunds.length, 2); assert(result.refunds.every(refund => refund.amount === '10000000'));
    }
    const mainJournal = await privateJournal('own-refunds');
    const own = await finalizeRefunds(args(mainJournal)); finalState(own); assert.equal(own.transactions.length, 2);
    const nonceAfterOwn = await provider.send('eth_getTransactionCount', [relayer.address, 'pending']);
    assert.equal(BigInt(nonceAfterOwn) - BigInt(initialNonce), 2n);
    const blockAfterOwn = await provider.send('eth_blockNumber', []);
    const mainJournalBefore = sha256(await readFile(mainJournal));
    const resumed = await finalizeRefunds(args(mainJournal)); finalState(resumed);
    assert.deepEqual(resumed.transactions, own.transactions); assert.deepEqual(resumed.refunds, own.refunds);
    assert.equal(await provider.send('eth_getTransactionCount', [relayer.address, 'pending']), nonceAfterOwn);
    assert.equal(await provider.send('eth_blockNumber', []), blockAfterOwn);
    assert.equal(sha256(await readFile(mainJournal)), mainJournalBefore);
    assert.equal(await provider.send('evm_revert', [initialSnapshot]), true);
    const partialSnapshot = await provider.send('evm_snapshot', []); await warp();
    await finalizeOther('559', 'third party finalizes first task');
    const partialJournal = await privateJournal('partial-refund');
    const partial = await finalizeRefunds(args(partialJournal)); finalState(partial);
    assert.equal(partial.transactions.length, 1); assert.equal(partial.transactions[0].name, 'refund-560');
    assert.equal(BigInt(await provider.send('eth_getTransactionCount', [relayer.address, 'pending'])), 1n);
    assert.equal(await provider.send('evm_revert', [partialSnapshot]), true);
    const externalSnapshot = await provider.send('evm_snapshot', []); await warp();
    await finalizeOther('559', 'third party finalizes both: first'); await finalizeOther('560', 'third party finalizes both: second');
    const external = await finalizeRefunds(args(await privateJournal('all-external'))); finalState(external);
    assert.equal(external.transactions.length, 0); assert.equal(BigInt(await provider.send('eth_getTransactionCount', [relayer.address, 'pending'])), 0n);
    assert.equal(await provider.send('evm_revert', [externalSnapshot]), true); await warp();
    const raceJournal = await privateJournal('prepared-race');
    let signedHash, raceTriggered = false, broadcastCalls = 0;
    const raceProvider = {
      send: async (method, params) => {
        if (!raceTriggered && signedHash && method === 'eth_getTransactionReceipt' && params[0] === signedHash) {
          const saved = JSON.parse(await readFile(raceJournal));
          assert.equal(saved.stages.length, 1); assert.equal(saved.stages[0].state, 'prepared'); assert.equal(saved.stages[0].transactionHash, signedHash);
          assert.equal(keccak256(saved.stages[0].rawTransaction), signedHash); assert.equal((await stat(raceJournal)).mode & 0o777, 0o600);
          raceTriggered = true; await finalizeOther('559', 'third party finalizes after our signed transaction is durable');
        }
        return provider.send(method, params);
      },
      broadcastTransaction: async raw => { broadcastCalls++; return provider.broadcastTransaction(raw); },
      waitForTransaction: (...params) => provider.waitForTransaction(...params),
    };
    const raceSigner = {
      provider: raceProvider, getAddress: () => relayer.getAddress(), populateTransaction: request => relayer.populateTransaction(request),
      signTransaction: async request => { const raw = await relayer.signTransaction(request); signedHash = keccak256(raw); return raw; },
    };
    await assert.rejects(() => finalizeRefunds({ ...args(raceJournal), relayer: raceSigner }), /Task was finalized elsewhere/);
    assert(raceTriggered); assert.equal(broadcastCalls, 0); assert.equal(BigInt(await provider.send('eth_getTransactionCount', [relayer.address, 'pending'])), 0n);
    const raceBytes = await readFile(raceJournal), raceSaved = JSON.parse(raceBytes);
    assert.equal(raceSaved.stages[0].state, 'prepared'); assert.equal(await provider.send('eth_getTransactionReceipt', [signedHash]), null);
    await assert.rejects(() => finalizeRefunds(args(raceJournal)), /Task was finalized elsewhere/);
    assert.equal(sha256(await readFile(raceJournal)), sha256(raceBytes));
    const raceInspection = await inspectRefunds(provider, manifest, exercise);
    assert.equal(raceInspection.state.accountBalance, '10000000'); assert.deepEqual(raceInspection.plan.pendingTasks, ['560']);
    const canonical = await publicProvider.send('eth_getBlockByNumber', [fork.number, false]); assert.equal(canonical.hash, fork.hash, 'Public fork block reorganized');
    assert.equal(BigInt(await publicProvider.send('eth_chainId', [])), chainId);
    const sourceAfter = await sourceRecord(); assert.equal(sourceAfter.sha256, source.sha256); assert.equal(sourceAfter.revision, source.revision); assert.equal(sourceAfter.dirty, false);
    assert.deepEqual(await toolHashes(), hashes); assert.equal(sha256(await readFile(anvil)), binarySha256);
    assert.equal(sha256(await readFile(join(agentRoot, 'reports/deployment.json'))), sha256(manifestBytes));
    assert.equal(sha256(await readFile(join(agentRoot, 'reports/exercise.json'))), sha256(exerciseBytes));
    assert(Object.keys(proxy.forwarded).every(method => allowed.has(method)));
    const report = {
      version: 'brainchain.pq-refund-fork-rehearsal.v1', recordedAt: new Date().toISOString(), result: 'passed', environment,
      provenance: { prototype: source, toolHashes: hashes, publishedInputBytes: { deploymentSha256: sha256(manifestBytes), exerciseSha256: sha256(exerciseBytes) }, publishedCanonicalHashes: initial.source.evidence,
        node: process.version, ethers: requireAgent('ethers').version, anvil: { version, binarySha256, hardfork: nodeInfo.hardFork } },
      fork: { upstream, selection: values['fork-block'] ? 'explicit canonical historical block' : 'canonical latest at start', chainId: String(chainId), number: forkBlock, hash: fork.hash, timestamp: String(BigInt(fork.timestamp)), recheckedCanonical: true, proxy: { bind: '127.0.0.1', readonlyAllowlist: [...allowed].sort(), forwarded: proxy.forwarded, rejected: proxy.rejected } },
      initial, timewarp, relayer: relayer.address,
      cases: {
        earlyDeadline: { rejectedBeforeJournal: true, relayerNonceUnchanged: true },
        ownFinalization: own,
        sameJournalResume: { result: 'passed', transactionHashes: resumed.transactions.map(tx => tx.transactionHash), additionalTransactions: 0, journalUnchanged: true, blockNumberUnchanged: true },
        thirdPartyFirst: partial, bothThirdPartyFirst: external,
        preparedRace: { result: 'stopped for manual journal reconciliation', signedTransactionHash: signedHash, journalSha256: sha256(raceBytes), stage: 'prepared', broadcastCalls, resumedWithoutBroadcast: true, accountBalance: raceInspection.state.accountBalance, pendingTasks: raceInspection.plan.pendingTasks },
      },
      thirdPartyTransactions,
      assertions: { publicBroadcasts: 0, publicSigningCalls: 0, operatorKeysRead: 0, pqRootSignatures: 0, localOnlyFunding: true, originalEvidenceUnchanged: true, finalizationOwnerNonce: '3', finalizationGrantSpent: '20000000', finalizationGrantRevoked: true },
      limitations: [
        'A local EVM fork rehearsal of permissionless timeout refunds, not a public-chain settlement or Nitro execution/fee proof. All generated-wallet transactions and time changes occurred on loopback Anvil.',
        'The public RPC connection forwards only the recorded explicit read-only methods. No signing, send, administration or Anvil mutation method is forwarded upstream.',
        'Snapshot branches deliberately reset local state and use fresh private journals. Local transaction hashes and receipts are temporary evidence and are not public-chain transactions.',
        'No PQ root was unlocked or used. The tool prepares an unsigned withdrawal description only; 20 refunded tokens stay in the original account in successful branches, owner nonce remains3 and spending stays charged.',
        'Third-party refunds before preparation are reconciled. A race after signing preserves the prepared journal and stops; it does not automatically discard, replace or skip a signed transaction.',
        'Reproducing after public settlement requires the recorded historical fork block and RPC archive availability. Canonical-block checks are RPC observations, not finality proofs or an independent security audit.',
      ],
    };
    await mkdir(dirname(output), { recursive: true }); await writeFile(output, JSON.stringify(json(report), null, 2) + '\n', { flag: 'wx', mode: 0o644 });
    console.log(JSON.stringify({ result: 'passed', environment, forkBlock, cases: Object.keys(report.cases), publicBroadcasts: 0 }));
  } finally {
    provider?.destroy(); publicProvider?.destroy(); if (node) await stop(node);
    if (proxy) { proxy.proxy.closeAllConnections(); await new Promise(resolve => proxy.proxy.close(resolve)); }
    await rm(temporary, { recursive: true, force: true });
  }
}

main().catch(error => { console.error(error.message.replaceAll(agentRoot, '$PQ_AGENT/').replaceAll(directory, '$PQ_FOLLOWUP/')); process.exitCode = 1; });
