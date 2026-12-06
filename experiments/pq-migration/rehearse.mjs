import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { once } from 'node:events';
import { lstat, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { createSigner } from '../pq-agent/sdk/signer.mjs';
import { sourceRecord } from '../pq-agent/sdk/provenance.mjs';
import { compilerProfile, HELPER_HASH } from '../pq-agent/scripts/deploy.mjs';
import { expectedVerifierRuntime, expectedAccountRuntime, verifyAccount } from '../pq-agent/sdk/account-verification.mjs';
import { CONTEXT_VERSION, REQUEST_VERSION, signIntent, verifyIntent } from '../pq-agent/sdk/requests.mjs';
import { authorizeDigest } from '../pq-agent/sdk/intents.mjs';
import { signReceipt, verifyReceipt } from '../pq-agent/sdk/receipts.mjs';
import { VERSION, migrationDigest, signMigration, verifyMigration } from './certificate.mjs';
import { reconcileHistory } from './inventory.mjs';

const requireAgent = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { Contract, ContractFactory, JsonRpcProvider, Wallet, ZeroAddress, concat, getAddress, getBytes, id, keccak256, parseEther, toBeHex, toQuantity, zeroPadValue } = requireAgent('ethers');
const directory = fileURLToPath(new URL('./', import.meta.url));
const agentRoot = fileURLToPath(new URL('../pq-agent/', import.meta.url));
const chainId = 274630n;
const gasPrice = 1_000_000_000n;
const unit = 1_000_000n;
const sha256 = value => createHash('sha256').update(value).digest('hex');
const command = (program, args, cwd = agentRoot) => execFileSync(program, args, { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
const sourceNames = ['certificate.mjs', 'inventory.mjs', 'rehearse.mjs', 'certificate.test.mjs', 'package.json', 'package-lock.json'];
const dependencyPins = {
  'lib/ethdilithium': 'ccdc874beed00253e5ed7818c0c4d40fb3989ccc',
  'lib/ethdilithium/lib/InterfaceVerifier': '5ec0596c7fad2fcdde8bdb2dd50565858c84007c',
  'lib/ethdilithium/lib/sstore2': '0a28fe61b6e81de9a05b462a24b9f4ba8c70d5b7',
  'lib/forge-std': 'f3dae6e6ee381f25eb6a246f7da9b85c91a68219',
  'lib/openzeppelin-contracts': 'dbb6104ce834628e473d2173bbc9d47f81a9eec3',
  'lib/brainchain': '9a056ff7e27f1a416cb7634b5e0da244d6c1e87a',
};

async function sources() {
  return Object.fromEntries(await Promise.all(sourceNames.map(async name => [name, sha256(await readFile(join(directory, name)))])));
}
function dependencies() {
  return Object.entries(dependencyPins).map(([path, revision]) => {
    assert.equal(command('git', ['-C', path, 'rev-parse', 'HEAD']), revision, `Unpinned dependency: ${path}`);
    command('git', ['-C', path, 'diff', '--quiet', 'HEAD', '--']);
    assert.equal(command('git', ['-C', path, 'ls-files', '--others', '--exclude-standard']), '', `Untracked dependency source: ${path}`);
    return { path, revision };
  });
}
async function unusedPort() {
  const server = createServer(); server.listen(0, '127.0.0.1'); await once(server, 'listening');
  const { port } = server.address();
  await new Promise((resolve, reject) => server.close(error => error ? reject(error) : resolve()));
  return port;
}
async function stop(node) {
  if (!node.pid || node.exitCode !== null || node.signalCode !== null) return;
  const exited = once(node, 'exit'); const timer = setTimeout(() => node.kill('SIGKILL'), 2000); timer.unref(); node.kill('SIGTERM');
  try { await exited; } finally { clearTimeout(timer); }
}

async function main() {
  const { values } = parseArgs({ options: { anvil: { type: 'string', default: '/tmp/brainchain-anvil-1.5.1/anvil' }, out: { type: 'string', default: join(directory, 'reports/rehearsal.json') } } });
  const output = resolve(values.out);
  try { await lstat(output); throw new Error('Output report already exists; choose --out NEW_FILE'); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  const anvil = await realpath(command('which', [values.anvil]));
  const version = command(anvil, ['--version']);
  assert(version.includes('1.5.1-v1.5.1') && version.includes('b0a9dd9ceda36f63e2326ce530c10e6916f4b8a2'), 'Use the calibrated official Anvil 1.5.1 release');
  const binarySha256 = sha256(await readFile(anvil));
  const source = await sourceRecord();
  assert.equal(source.dirty, false, 'Frozen account source must be clean');
  assert.equal(source.sha256, '239ac1fcc1da71e140da2a828ed3b641514640206387bf811b364c5ec9a7ded4', 'Frozen account source changed');
  const harness = await sources(); const dependencySource = dependencies();
  const nobleVersion = JSON.parse(await readFile(join(agentRoot, 'node_modules/@noble/post-quantum/package.json'), 'utf8')).version;
  assert.equal(nobleVersion, '0.7.1'); assert.equal(requireAgent('ethers').version, '6.17.0');
  const runtime = { node: process.version, noble: nobleVersion, ethers: requireAgent('ethers').version };
  const temporary = await mkdtemp(join(tmpdir(), 'brainchain-pq-migration-'));
  let node, provider;
  const signers = [];
  try {
    command('forge', ['build', 'src/PQVerifier.sol', 'src/PQAgentAccount.sol', 'test/fixtures/RehearsalContracts.sol', '--root', agentRoot, '--out', join(temporary, 'out'), '--cache-path', join(temporary, 'cache'), '--offline']);
    const artifact = async (name, sourceName = name) => JSON.parse(await readFile(join(temporary, 'out', `${sourceName}.sol`, `${name}.json`), 'utf8'));
    const accountArtifact = await artifact('PQAgentAccount'), verifierArtifact = await artifact('PQVerifier'), base = await artifact('ZKNOX_dilithium65');
    const verificationArtifacts = { account: accountArtifact, verifier: { ...verifierArtifact, asts: [base.ast] } };
    const compiler = compilerProfile(accountArtifact); assert.deepEqual(compilerProfile(verifierArtifact), compiler);
    const port = await unusedPort(); const endpoint = `http://127.0.0.1:${port}`;
    node = spawn(anvil, ['--host', '127.0.0.1', '--port', String(port), '--chain-id', String(chainId), '--hardfork', 'cancun', '--gas-limit', '30000000', '--base-fee', String(gasPrice), '--gas-price', String(gasPrice), '--no-priority-fee', '--accounts', '0', '--silent'], { cwd: temporary, stdio: ['ignore', 'ignore', 'ignore'] });
    let spawnError; node.on('error', error => { spawnError = error; });
    let ready = false;
    for (let attempt = 0; attempt < 100; attempt++) {
      if (spawnError) throw spawnError;
      assert.equal(node.exitCode, null, 'Anvil exited during startup');
      try {
        const reply = await fetch(endpoint, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'eth_chainId', params: [] }), signal: AbortSignal.timeout(500) });
        const result = await reply.json(); assert.equal(BigInt(result.result), chainId); ready = true; break;
      } catch (error) { if (error.code === 'ERR_ASSERTION') throw error; await delay(100); }
    }
    assert(ready, 'Anvil did not become ready');
    provider = new JsonRpcProvider(endpoint, undefined, { batchMaxCount: 1, cacheTimeout: -1 }); provider.pollingInterval = 50;
    const nodeInfo = await provider.send('anvil_nodeInfo', []);
    assert.equal(nodeInfo.hardFork, 'Cancun'); assert.equal(nodeInfo.environment.chainId, Number(chainId)); assert.equal(nodeInfo.forkConfig.forkUrl, null, 'Forked nodes are forbidden');
    const wallet = Wallet.createRandom().connect(provider);
    await provider.send('anvil_setBalance', [wallet.address, toQuantity(parseEther('100'))]);
    const fresh = () => { const signer = createSigner(); signers.push(signer); return signer; };
    const oldRoot = fresh(), newRoot = fresh(), oldSessions = [fresh(), fresh()], newSession = fresh(), worker = fresh();
    const transactions = [], negatives = [], deployments = [];
    async function mined(name, to, data, expectedError = null, gasLimit = 8_000_000n) {
      assert.equal(BigInt(await provider.send('eth_chainId', [])), chainId);
      const nonce = Number(BigInt(await provider.send('eth_getTransactionCount', [wallet.address, 'pending'])));
      const tx = await wallet.sendTransaction({ to, data, gasLimit, gasPrice, value: 0n, type: 0, chainId, nonce });
      for (let attempt = 0; attempt < 100; attempt++) {
        const receipt = await provider.send('eth_getTransactionReceipt', [tx.hash]);
        if (!receipt) { await delay(20); continue; }
        assert(BigInt(receipt.gasUsed) <= gasLimit, 'Receipt exceeds transaction gas cap');
        assert.equal(receipt.status, expectedError ? '0x0' : '0x1', `${name}: unexpected transaction status`);
        let error = null;
        if (expectedError) {
          const trace = await provider.send('debug_traceTransaction', [tx.hash, { tracer: 'callTracer' }]);
          for (const compiled of [accountArtifact, await artifact('TaskBoard')]) {
            try { const decoded = new Contract(ZeroAddress, compiled.abi).interface.parseError(trace.output); if (decoded) { error = decoded.name; break; } } catch (failure) { if (!['INVALID_ARGUMENT', 'BUFFER_OVERRUN'].includes(failure.code)) throw failure; }
          }
          assert.equal(error, expectedError, `${name}: wrong rejection`);
          negatives.push({ name, result: 'rejected onchain', error, transactionHash: tx.hash });
        }
        transactions.push({ name, hash: tx.hash, blockNumber: String(BigInt(receipt.blockNumber)), blockHash: receipt.blockHash, to, status: Number(BigInt(receipt.status)), gasUsed: String(BigInt(receipt.gasUsed)), error });
        return receipt;
      }
      throw new Error('Local transaction was not mined');
    }
    const calibration = await mined('Cancun calldata calibration', Wallet.createRandom().address, '0x' + 'ab'.repeat(1024), null, 100_000n);
    assert.equal(BigInt(calibration.gasUsed), 37_384n, 'Cancun calibration failed');
    async function deploy(name, args, sourceName = name) {
      const compiled = await artifact(name, sourceName); assert.deepEqual(compilerProfile(compiled), compiler);
      for (const [path, entry] of Object.entries(compiled.metadata.sources)) assert.equal(keccak256(await readFile(join(agentRoot, path))), entry.keccak256, `Compiled source mismatch: ${path}`);
      const init = await new ContractFactory(compiled.abi, compiled.bytecode.object).getDeployTransaction(...args);
      const receipt = await mined(`deploy ${name}`, null, init.data, null, 20_000_000n);
      const address = getAddress(receipt.contractAddress);
      deployments.push({ name, address, block: String(BigInt(receipt.blockNumber)), initCodeHash: keccak256(init.data), runtimeCodeHash: keccak256(await provider.getCode(address)) });
      return new Contract(address, compiled.abi, provider);
    }
    const helperBytes = '0x' + (await readFile(join(agentRoot, 'lib/ethdilithium/test/f1600_170.hex'), 'utf8')).trim(); assert.equal(keccak256(helperBytes), HELPER_HASH);
    const helperReceipt = await mined('deploy Keccak helper', null, concat(['0x61', toBeHex(getBytes(helperBytes).length, 2), '0x8061000b5f395ff3', helperBytes]), null, 20_000_000n);
    const helper = getAddress(helperReceipt.contractAddress); assert.equal(keccak256(await provider.getCode(helper)), HELPER_HASH);
    const verifier = await deploy('PQVerifier', [helper]);
    assert.equal(await provider.getCode(verifier.target), expectedVerifierRuntime(verifierArtifact, helper, base.ast));
    const token = await deploy('RehearsalToken', [], 'RehearsalContracts');
    const decisions = await deploy('DecisionLog', [wallet.address, wallet.address]);
    const models = await deploy('ModelRegistry', [wallet.address]);
    const board = await deploy('TaskBoard', [token.target, decisions.target, models.target, ZeroAddress, wallet.address, wallet.address, [8000, 8000, 8000, 60, 604800, 300, 300, 300, unit]]);
    const oldAccount = await deploy('PQAgentAccount', [verifier.target, board.target, oldRoot.keyHash]);
    const newAccount = await deploy('PQAgentAccount', [verifier.target, board.target, newRoot.keyHash]);
    const verifierCodeHash = keccak256(await provider.getCode(verifier.target));
    const boardCodeHash = keccak256(await provider.getCode(board.target)), tokenCodeHash = keccak256(await provider.getCode(token.target));
    const manifests = new Map();
    for (const [account, root] of [[oldAccount, oldRoot], [newAccount, newRoot]]) {
      const runtime = expectedAccountRuntime(accountArtifact, { verifier: verifier.target, verifierCodeHash, board: board.target, token: token.target, ownerKeyHash: root.keyHash });
      assert.equal(await provider.getCode(account.target), runtime);
      manifests.set(account.target, {
        chainId: String(chainId), board: board.target, token: token.target, boardRuntimeCodeHash: boardCodeHash, tokenRuntimeCodeHash: tokenCodeHash,
        account: { address: account.target, creationCodeHash: keccak256(accountArtifact.bytecode.object), runtimeCodeHash: keccak256(runtime) },
        verifier: { address: verifier.target, creationCodeHash: keccak256(verifierArtifact.bytecode.object), runtimeCodeHash: verifierCodeHash },
        helper: { address: helper, runtimeCodeHash: HELPER_HASH }, owner: { publicKey: root.publicKey, publicKeyHash: root.publicKeyHash, expandedKeyHash: root.keyHash },
      });
    }
    const context = account => ({ chainId: String(chainId), account: account.target, board: board.target, token: token.target });
    const trusted = (account, root, delegation) => ({ version: CONTEXT_VERSION, suite: 'ML-DSA-65', ...context(account), ownerKeyHash: root.keyHash, ...(delegation ? { delegation } : {}) });
    const timestamp = async () => BigInt((await provider.send('eth_getBlockByNumber', ['latest', false])).timestamp);
    async function signed(account, root, action, parameters, signer = root, delegation) {
      return signIntent(signer, { version: REQUEST_VERSION, suite: 'ML-DSA-65', context: context(account), action, parameters }, trusted(account, root, delegation), Number(await timestamp()));
    }
    async function relay(name, account, root, envelope, delegation, error) {
      await verifyAccount(provider, manifests.get(account.target), verificationArtifacts);
      const tx = verifyIntent(envelope, trusted(account, root, delegation), Number(await timestamp()));
      return mined(name, tx.to, tx.data, error);
    }
    await mined('fund old account with 100 fixture tokens', token.target, token.interface.encodeFunctionData('mint', [oldAccount.target, 100n * unit]));
    const now = await timestamp(), expiry = String(now + 86400n), oldDeadline = String(now + 3600n);
    const grants = [];
    for (let i = 0; i < oldSessions.length; i++) {
      const grant = { keyHash: oldSessions[i].keyHash, perPostCap: String(20n * unit), totalCap: String(40n * unit), validAfter: String(now), validUntil: expiry };
      const envelope = await signed(oldAccount, oldRoot, 'authorize', { grant, nonce: String(i), expiry });
      await relay(`authorize old session ${i + 1}`, oldAccount, oldRoot, envelope);
      grants.push({ ...grant, id: envelope.digest, signer: oldSessions[i] });
      const post = { id: envelope.digest, bounty: String((i === 0 ? 20n : 15n) * unit), deadline: oldDeadline, briefHash: id(`local old task ${i + 1}`), briefURI: `urn:brainchain:local-migration:old:${i + 1}`, nonce: '0', expiry };
      await relay(`post old task ${i + 1}`, oldAccount, oldRoot, await signed(oldAccount, oldRoot, 'post', post, oldSessions[i], { id: post.id, keyHash: grant.keyHash }), { id: post.id, keyHash: grant.keyHash });
    }

    async function observe() {
      const block = await provider.send('eth_getBlockByNumber', ['latest', false]);
      const blockTag = { blockHash: block.hash, requireCanonical: true };
      const view = async (contract, method, args = []) => contract.interface.decodeFunctionResult(method, await provider.send('eth_call', [{ to: contract.target, data: contract.interface.encodeFunctionData(method, args) }, blockTag]))[0];
      const histories = [];
      for (const [account, root] of [[oldAccount, oldRoot], [newAccount, newRoot]]) {
        const checked = await verifyAccount(provider, manifests.get(account.target), verificationArtifacts);
        assert.equal(checked.block.hash, block.hash, 'Head changed during migration snapshot');
        const creationBlock = deployments.find(entry => entry.address === account.target).block;
        const logs = await provider.send('eth_getLogs', [{ address: account.target, fromBlock: toQuantity(BigInt(creationBlock)), toBlock: block.number }]);
        const events = logs.map(log => {
          assert.equal(log.removed, false, 'Removed log');
          const parsed = account.interface.parseLog(log); assert(parsed, 'Unknown account event');
          return { name: parsed.name, ...Object.fromEntries(parsed.fragment.inputs.map((input, i) => [input.name, String(parsed.args[i])])) };
        });
        const grantStates = [];
        for (const event of events.filter(event => event.name === 'Authorized')) {
          const decoded = account.interface.decodeFunctionResult('delegations', await provider.send('eth_call', [{ to: account.target, data: account.interface.encodeFunctionData('delegations', [event.id]) }, blockTag]));
          grantStates.push({ id: event.id, ...Object.fromEntries(['keyHash', 'perPostCap', 'totalCap', 'spent', 'validAfter', 'validUntil', 'nonce'].map(key => [key, String(decoded[key])])), revoked: decoded.revoked });
        }
        grantStates.sort((a, b) => a.id.localeCompare(b.id));
        const tasks = [];
        for (const event of events.filter(event => event.name === 'Posted')) {
          const task = await view(board, 'get', [event.taskId]);
          assert.equal(task.poster, account.target, 'Escrow poster changed');
          assert.equal(await view(account, 'posted', [event.taskId]), event.id, 'Account task mapping changed');
          tasks.push({ id: event.taskId, poster: task.poster, bounty: String(task.bounty), deadline: String(task.deadline), status: String(task.status), briefHash: task.briefHash, delegationId: event.id });
        }
        tasks.sort((a, b) => Number(BigInt(a.id) - BigInt(b.id)));
        const boardLogs = await provider.send('eth_getLogs', [{ address: board.target, fromBlock: toQuantity(BigInt(creationBlock)), toBlock: block.number, topics: [board.interface.getEvent('Posted').topicHash, null, zeroPadValue(account.target, 32)] }]);
        assert.deepEqual(boardLogs.map(log => String(board.interface.parseLog(log).args.id)).sort(), tasks.map(task => task.id).sort(), 'Account and TaskBoard task histories differ');
        const ownerNonce = String(await view(account, 'ownerNonce'));
        const counts = reconcileHistory(events, ownerNonce, grantStates, tasks);
        histories.push({ identity: { address: account.target, publicKey: root.publicKey, publicKeyHash: root.publicKeyHash, keyHash: root.keyHash, codeHash: checked.codeHashes.account, verifier: verifier.target, verifierCodeHash, helper, helperCodeHash: HELPER_HASH, creationBlock, ownerNonce }, grants: grantStates, tasks, counts, events });
      }
      const balances = { old: String(await view(token, 'balanceOf', [oldAccount.target])), new: String(await view(token, 'balanceOf', [newAccount.target])), escrow: String(await view(token, 'balanceOf', [board.target])) };
      const totalSupply = String(await view(token, 'totalSupply'));
      assert.equal(Object.values(balances).reduce((sum, amount) => sum + BigInt(amount), 0n), 100n * unit, 'Token conservation failed');
      assert.equal(totalSupply, String(100n * unit));
      assert.equal((await provider.send('eth_getBlockByNumber', [block.number, false])).hash, block.hash, 'Snapshot block no longer canonical');
      assert.equal(BigInt(await provider.send('eth_chainId', [])), chainId);
      return { snapshot: { number: String(BigInt(block.number)), hash: block.hash, timestamp: String(BigInt(block.timestamp)) }, old: histories[0], new: histories[1], balances };
    }
    const initial = await observe();
    assert.deepEqual(initial.balances, { old: '65000000', new: '0', escrow: '35000000' });
    assert.deepEqual(initial.old.counts, { authorized: 2, revoked: 0, withdrawn: 0, posted: 2 });
    assert.deepEqual(initial.new.counts, { authorized: 0, revoked: 0, withdrawn: 0, posted: 0 });
    const oldReceiptContext = {
      chainId: String(chainId), account: oldAccount.target, board: board.target,
      taskId: initial.old.tasks[0].id, delegationId: initial.old.tasks[0].delegationId,
      requestHash: initial.old.tasks[0].briefHash, resultHash: id('local old synthetic result'), signerKeyHash: worker.publicKeyHash,
    };
    const oldReceipt = signReceipt(worker, { ...oldReceiptContext, resultURI: 'urn:brainchain:local-migration:old-result', issuedAt: String(now) });
    assert(verifyReceipt(oldReceipt, oldReceiptContext));
    const newGrant = { keyHash: newSession.keyHash, perPostCap: String(10n * unit), totalCap: String(20n * unit), validAfter: String(now), validUntil: expiry, nonce: '0', expiry };
    newGrant.id = authorizeDigest(context(newAccount), newGrant, '0', expiry);
    const nextTask = String(await board.count() + 1n), newBrief = id('local destination task');
    const plan = {
      version: VERSION, suite: 'ML-DSA-65', chainId: String(chainId), migrationId: id(`local migration ${initial.snapshot.hash}`), deadline: expiry, snapshot: initial.snapshot,
      board: { address: board.target, codeHash: boardCodeHash }, token: { address: token.target, codeHash: tokenCodeHash },
      oldAccount: initial.old.identity, newAccount: initial.new.identity, grants: initial.old.grants, tasks: initial.old.tasks, balances: initial.balances,
      transfer: { to: newAccount.target, amount: initial.balances.old, nonce: '4', refundAmount: initial.balances.escrow, refundNonce: '5' }, newGrant,
      worker: { publicKeyHash: worker.publicKeyHash, chainId: String(chainId), account: newAccount.target, board: board.target, delegationId: newGrant.id, taskId: nextTask, requestHash: newBrief },
    };
    const certificate = signMigration(plan, oldRoot, newRoot);
    verifyMigration(certificate, plan, await timestamp());
    const checkpoints = [];
    const checkpoint = (name, state) => checkpoints.push({ name, block: state.snapshot, ownerNonces: { old: state.old.identity.ownerNonce, new: state.new.identity.ownerNonce }, grants: { old: state.old.grants, new: state.new.grants }, tasks: { old: state.old.tasks, new: state.new.tasks }, balances: state.balances, eventCounts: { old: state.old.counts, new: state.new.counts } });
    checkpoint('certified initial state', initial);
    function rejects(name, action) { assert.throws(action); negatives.push({ name, result: 'rejected before signing or transfer' }); }
    for (const [name, change] of [
      ['changed destination', p => { p.transfer.to = wallet.address; }],
      ['changed destination root', p => { p.newAccount.publicKey = oldRoot.publicKey; }],
      ['changed account code', p => { p.newAccount.codeHash = id('other code'); }],
      ['changed chain', p => { p.chainId = '1'; }],
      ['changed worker context', p => { p.worker.publicKeyHash = oldRoot.publicKeyHash; }],
      ['incomplete grant inventory', p => { p.grants = p.grants.slice(1); }],
      ['changed escrow poster', p => { p.tasks[0].poster = newAccount.target; }],
    ]) { const changed = structuredClone(plan); change(changed); rejects(name, () => verifyMigration({ ...certificate, plan: changed }, plan, now)); }
    rejects('omitted Authorized log', () => reconcileHistory(initial.old.events.filter((event, i) => i !== initial.old.events.findIndex(e => e.name === 'Authorized')), initial.old.identity.ownerNonce, initial.old.grants.slice(1), initial.old.tasks));
    rejects('omitted Posted log', () => reconcileHistory(initial.old.events.filter((event, i) => i !== initial.old.events.findIndex(e => e.name === 'Posted')), initial.old.identity.ownerNonce, initial.old.grants, initial.old.tasks.slice(1)));
    for (const [name, change] of [
      ['destination deployment key substitution', manifest => { manifest.owner = { publicKey: oldRoot.publicKey, publicKeyHash: oldRoot.publicKeyHash, expandedKeyHash: oldRoot.keyHash }; }],
      ['destination deployment code substitution', manifest => { manifest.account.runtimeCodeHash = id('different runtime'); }],
      ['destination deployment chain substitution', manifest => { manifest.chainId = '1'; }],
    ]) {
      const changed = structuredClone(manifests.get(newAccount.target)); change(changed);
      await assert.rejects(() => verifyAccount(provider, changed, verificationArtifacts));
      negatives.push({ name, result: 'rejected against live local deployment and source artifacts' });
    }
    function assertCutover(state, revokedCount) {
      const expectedOld = { ...plan.oldAccount, ownerNonce: String(BigInt(plan.oldAccount.ownerNonce) + BigInt(revokedCount)) };
      assert.deepEqual(state.old.identity, expectedOld, 'Old account identity/nonce changed');
      assert.deepEqual(state.new.identity, plan.newAccount, 'Destination identity/nonce changed');
      assert.deepEqual(state.old.grants, plan.grants.map((grant, i) => ({ ...grant, revoked: i < revokedCount })), 'Delegation state raced with migration');
      assert.deepEqual(state.new.grants, [], 'Destination was used');
      assert.deepEqual(state.old.tasks, plan.tasks, 'Old escrow inventory raced with migration');
      assert.deepEqual(state.new.tasks, [], 'Destination posted unexpectedly');
      assert.deepEqual(state.balances, plan.balances, 'Balances raced with migration');
    }
    const revocations = [];
    for (let i = 0; i < plan.grants.length; i++) revocations.push(await signed(oldAccount, oldRoot, 'revoke', { id: plan.grants[i].id, nonce: String(2 + i), expiry }));
    const oldSessionGrant = grants[0];
    const stalePost = await signed(oldAccount, oldRoot, 'post', { id: oldSessionGrant.id, bounty: String(unit), deadline: oldDeadline, briefHash: id('session race'), briefURI: 'urn:brainchain:local-migration:race', nonce: '1', expiry }, oldSessionGrant.signer, { id: oldSessionGrant.id, keyHash: oldSessionGrant.keyHash });
    const branch = await provider.send('evm_snapshot', []); const beforeBranch = transactions.length;
    await relay('race: old session posts after certificate', oldAccount, oldRoot, stalePost, { id: oldSessionGrant.id, keyHash: oldSessionGrant.keyHash });
    for (let i = 0; i < revocations.length; i++) await relay(`race: revoke grant ${i + 1}`, oldAccount, oldRoot, revocations[i]);
    const raced = await observe();
    rejects('valid session race changes spending without changing planned root nonce', () => assertCutover(raced, revocations.length));
    const raceEvidence = { transactions: transactions.splice(beforeBranch), balances: raced.balances, oldOwnerNonce: raced.old.identity.ownerNonce, grants: raced.old.grants, taskCount: raced.old.tasks.length, outcome: 'transfer aborted; local snapshot restored for the separate success path' };
    assert.equal(await provider.send('evm_revert', [branch]), true);
    for (let i = 0; i < revocations.length; i++) { assertCutover(await observe(), i); await relay(`revoke old grant ${i + 1}`, oldAccount, oldRoot, revocations[i]); }
    const cutover = await observe(); assertCutover(cutover, revocations.length); checkpoint('all old grants revoked and snapshot rechecked', cutover);
    await relay('old session rejected after revocation', oldAccount, oldRoot, stalePost, { id: oldSessionGrant.id, keyHash: oldSessionGrant.keyHash }, 'GrantRevoked');
    const initialTransfer = await signed(oldAccount, oldRoot, 'withdraw', { to: plan.transfer.to, amount: plan.transfer.amount, nonce: plan.transfer.nonce, expiry });
    const alteredTransfer = structuredClone(initialTransfer); alteredTransfer.request.parameters.to = wallet.address;
    rejects('signed withdrawal recipient substitution', () => verifyIntent(alteredTransfer, trusted(oldAccount, oldRoot), Number(now)));
    await mined('onchain withdrawal recipient substitution rejected', oldAccount.target,
      oldAccount.interface.encodeFunctionData('withdraw', [wallet.address, plan.transfer.amount, plan.transfer.nonce, expiry, oldRoot.expandedKey, initialTransfer.signature]), 'BadSignature');
    assertCutover(await observe(), revocations.length);
    verifyMigration(certificate, plan, await timestamp());
    // The existing contract receives only its ordinary withdrawal, never this offchain certificate.
    await relay('transfer available 65 tokens without certificate calldata', oldAccount, oldRoot, initialTransfer);
    await relay('withdrawal replay rejected', oldAccount, oldRoot, initialTransfer, undefined, 'BadNonce');
    const transferred = await observe(); assert.deepEqual(transferred.balances, { old: '0', new: '65000000', escrow: '35000000' }); checkpoint('available funds moved', transferred);
    rejects('certificate cannot restart after old owner nonce advances', () => assertCutover(transferred, 0));
    const targetGrant = Object.fromEntries(['keyHash', 'perPostCap', 'totalCap', 'validAfter', 'validUntil'].map(key => [key, newGrant[key]]));
    await relay('new root authorizes destination session', newAccount, newRoot, await signed(newAccount, newRoot, 'authorize', { grant: targetGrant, nonce: '0', expiry }));
    const post = { id: newGrant.id, bounty: String(10n * unit), deadline: String(now + 7200n), briefHash: newBrief, briefURI: 'urn:brainchain:local-migration:new', nonce: '0', expiry };
    const destinationDelegation = { id: newGrant.id, keyHash: newSession.keyHash };
    await relay('destination session posts new task', newAccount, newRoot, await signed(newAccount, newRoot, 'post', post, newSession, destinationDelegation), destinationDelegation);
    assert.equal(String(await board.count()), nextTask);
    const afterPost = await observe(); assert.equal(afterPost.new.tasks[0].poster, newAccount.target); assert.deepEqual(afterPost.balances, { old: '0', new: '55000000', escrow: '45000000' }); checkpoint('new session and worker context enrolled', afterPost);
    const expectedReceipt = { chainId: plan.worker.chainId, account: plan.worker.account, board: plan.worker.board, taskId: plan.worker.taskId, delegationId: plan.worker.delegationId, requestHash: plan.worker.requestHash, resultHash: id('local synthetic result'), signerKeyHash: plan.worker.publicKeyHash };
    const receipt = signReceipt(worker, { ...expectedReceipt, resultURI: 'urn:brainchain:local-migration:result', issuedAt: String(await timestamp()) });
    assert(verifyReceipt(receipt, expectedReceipt));
    assert.equal(verifyReceipt(receipt, { ...expectedReceipt, account: oldAccount.target }), false);
    assert.equal(verifyReceipt(oldReceipt, expectedReceipt), false);
    negatives.push({ name: 'new worker receipt replay in old account context', result: 'rejected offchain' });
    negatives.push({ name: 'old worker receipt replay in destination context', result: 'rejected offchain' });
    await provider.send('evm_setNextBlockTimestamp', [Number(BigInt(oldDeadline) + 1n)]); await provider.send('evm_mine', []);
    const refundEvidence = [];
    for (const task of plan.tasks) {
      const current = await board.get(task.id); assert.equal(current.poster, oldAccount.target); assert.equal(current.status, 1n); assert.equal(String(current.bounty), task.bounty);
      const minedRefund = await mined(`finalize unfilled old task ${task.id}`, board.target, board.interface.encodeFunctionData('finalize', [task.id]));
      const refund = minedRefund.logs.filter(log => getAddress(log.address) === board.target).map(log => board.interface.parseLog(log)).find(log => log?.name === 'BountyRefunded');
      assert(refund); assert.equal(String(refund.args.id), task.id); assert.equal(refund.args.poster, oldAccount.target); assert.equal(String(refund.args.amount), task.bounty); assert.equal(refund.args.reason, 0n);
      refundEvidence.push({ taskId: task.id, poster: refund.args.poster, amount: String(refund.args.amount), reason: 'NotHired', transactionHash: minedRefund.transactionHash });
    }
    const refunded = await observe(); assert.deepEqual(refunded.balances, { old: '35000000', new: '55000000', escrow: '10000000' });
    assert(refunded.old.tasks.every(task => task.status === '7' && task.poster === oldAccount.target));
    assert.deepEqual(refunded.old.grants, cutover.old.grants); checkpoint('old escrows refunded to old account', refunded);
    assert.equal(refundEvidence.reduce((sum, item) => sum + BigInt(item.amount), 0n), BigInt(plan.transfer.refundAmount));
    assert.equal(refunded.old.identity.ownerNonce, plan.transfer.refundNonce);
    const refundTransfer = await signed(oldAccount, oldRoot, 'withdraw', { to: plan.transfer.to, amount: plan.transfer.refundAmount, nonce: plan.transfer.refundNonce, expiry });
    await relay('old root forwards 35 refunded tokens', oldAccount, oldRoot, refundTransfer);
    await relay('refund withdrawal replay rejected', oldAccount, oldRoot, refundTransfer, undefined, 'BadNonce');
    const final = await observe();
    assert.deepEqual(final.balances, { old: '0', new: '90000000', escrow: '10000000' });
    assert.equal(final.old.identity.ownerNonce, '6'); assert.equal(final.new.identity.ownerNonce, '1');
    assert.deepEqual(final.old.grants, cutover.old.grants); assert.equal(final.new.grants[0].nonce, '1'); assert.equal(final.new.grants[0].spent, '10000000');
    assert.equal(final.new.tasks[0].status, '1'); checkpoint('migration and delayed refund transfer complete', final);
    const sourceAfter = await sourceRecord(); assert.equal(sourceAfter.sha256, source.sha256); assert.equal(sourceAfter.dirty, false);
    assert.deepEqual(await sources(), harness); assert.deepEqual(dependencies(), dependencySource); assert.equal(sha256(await readFile(anvil)), binarySha256);
    const report = {
      version: 'brainchain.local-account-migration-report.v1', generatedAt: new Date().toISOString(), environment: 'ephemeral-loopback-Anvil-only', chainId: String(chainId), suite: 'ML-DSA-65', compiler,
      provenance: { source, sourceRevisionAtEnd: sourceAfter.revision, harness, runtime, dependencies: dependencySource, anvil: { version, binarySha256, hardfork: nodeInfo.hardFork, forked: false, calibrationGasUsed: String(BigInt(calibration.gasUsed)) }, helperRuntimeCodeHash: HELPER_HASH },
      deployments, certificate, checkpoints, transactions, negatives, raceEvidence,
      workerReceipts: { old: { envelope: oldReceipt, trustedExpected: oldReceiptContext, accepted: true }, new: { envelope: receipt, trustedExpected: expectedReceipt, accepted: true }, crossContextReplayAccepted: false }, refundEvidence,
      assertions: { bothRootPossession: true, exactRuntimeAndDomain: true, rootAndSessionEventReconciliation: true, allOldGrantsRevoked: true, staleRaceRejected: true, oldPosterPreserved: true, newSessionPost: true, workerReenrolled: true, delayedRefundForwardedByOldRoot: true, conservedTokenUnits: '100000000', finalOldOwnerNonce: '6', finalNewOwnerNonce: '1' },
      limitations: [
        'Local rehearsal of an orderly handoff between two existing immutable ML-DSA-65 accounts while both roots work. No SLH-DSA migration, algorithm agility, lost-root recovery, production custody or chain-wide quantum resistance.',
        'The dual-root certificate is offchain metadata. Existing V1 contract withdrawals enforce only their domain, recipient, amount, owner nonce and expiry; the certificate is never submitted or enforced onchain.',
        'No global freeze exists. The old root can create new grants or withdraw elsewhere, and operations are not atomic. After every known grant is revoked, balances, grants and task history must still match the approved snapshot; a race requires aborting and a fresh plan.',
        'Inventory completeness assumes honest canonical RPC history from trusted deployment blocks. Root-event counts are reconciled with ownerNonce and each session post count/spend with storage; these are not event inclusion proofs.',
        'Only still-open, unfilled local tasks are finalized here. Other task outcomes may pay workers or follow different refund rules. Old escrow retains the old poster and later refunds require another valid old-root signature.',
        'Worker enrollment and work receipt verification are offchain. No hire, grading, payout, autonomous recovery or durable production migration journal is demonstrated.',
        'This run uses generated in-memory keys and fixture tokens on a nonforked ephemeral node, even though its chain ID matches testnet for SDK compatibility. No public RPC, operator keys or public transactions. Local transaction hashes disappear with the node.',
        'Unaudited prototype; helper source-generator provenance gap and classical relayer, TaskBoard administration and parent-chain assumptions remain. No independent audit or Nitro fee claim.',
      ],
    };
    await mkdir(dirname(output), { recursive: true }); await writeFile(output, JSON.stringify(report, null, 2) + '\n', { flag: 'wx', mode: 0o644 });
    console.log(JSON.stringify({ result: 'passed', localOnly: true, finalBalances: final.balances, negativeCases: negatives.length, transactionCount: transactions.length }));
  } finally {
    for (const signer of signers) signer.destroy(); provider?.destroy(); if (node) await stop(node); await rm(temporary, { recursive: true, force: true });
  }
}

main().catch(error => { console.error(error.message.replaceAll(agentRoot, '$PQ_AGENT/').replaceAll(directory, '$PQ_MIGRATION/')); process.exitCode = 1; });
