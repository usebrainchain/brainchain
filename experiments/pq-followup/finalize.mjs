import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { lstat, readFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { withDeploymentJournal } from '../pq-agent/sdk/deployment-journal.mjs';
import { readRelayer } from '../pq-agent/sdk/relayer.mjs';
import { assertSourceUnchanged, sourceRecord } from '../pq-agent/sdk/provenance.mjs';
import { readJson, writeJson } from '../pq-agent/scripts/input.mjs';
import { inspectRefunds, originalEvidence } from './inspect.mjs';

const require = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { JsonRpcProvider, Interface, getAddress, keccak256, toUtf8Bytes, toQuantity } = require('ethers');
const prototype = new URL('../pq-agent/', import.meta.url);
const limits = Object.freeze({ maxGasLimit: '500000', maxFeePerGas: '1000000000', maxTotalCost: '500000000000000' });
const tokenABI = new Interface(['event Transfer(address indexed from,address indexed to,uint256 value)']);
const json = value => JSON.parse(JSON.stringify(value, (_, item) => typeof item === 'bigint' ? item.toString() : item));

async function toolHashes() {
  return Object.fromEntries(await Promise.all(['inspect.mjs', 'finalize.mjs'].map(async name => [name,
    createHash('sha256').update(await readFile(new URL(name, import.meta.url))).digest('hex')])));
}

async function canonicalReceipt(provider, transactionHash) {
  const receipt = await provider.send('eth_getTransactionReceipt', [transactionHash]);
  assert(receipt?.status === '0x1', 'Refund transaction is not successful');
  const block = await provider.send('eth_getBlockByNumber', [receipt.blockNumber, false]);
  assert.equal(block?.hash?.toLowerCase(), receipt.blockHash.toLowerCase(), 'Refund receipt is no longer canonical');
  return receipt;
}

async function refundEvidence(provider, exercise, boardABI, task, block) {
  const posted = await canonicalReceipt(provider, task.transactionHash);
  assert(BigInt(posted.blockNumber) <= BigInt(block.number));
  const logs = await provider.send('eth_getLogs', [{ address: exercise.context.board,
    fromBlock: posted.blockNumber, toBlock: toQuantity(BigInt(block.number)),
    topics: boardABI.encodeFilterTopics('BountyRefunded', [task.taskId, exercise.context.account]) }]);
  assert.equal(logs.length, 1, 'Expected exactly one refund for the original task');
  const receipt = await canonicalReceipt(provider, logs[0].transactionHash);
  assert(BigInt(receipt.blockNumber) <= BigInt(block.number), 'Refund is outside the inspected snapshot');
  const matching = (address, abi, name) => receipt.logs.filter(log => getAddress(log.address) === address)
    .map(log => { try { return abi.parseLog(log); } catch { return null; } }).filter(log => log?.name === name);
  const refunds = matching(exercise.context.board, boardABI, 'BountyRefunded').filter(event => event.args.id.toString() === task.taskId);
  assert.equal(refunds.length, 1);
  assert.equal(getAddress(refunds[0].args.poster), exercise.context.account);
  assert.equal(refunds[0].args.amount.toString(), task.bounty);
  assert.equal(refunds[0].args.reason, 0n, 'Task was not refunded as an unfilled task');
  const transfers = matching(exercise.context.token, tokenABI, 'Transfer').filter(event =>
    getAddress(event.args.from) === exercise.context.board && getAddress(event.args.to) === exercise.context.account
    && event.args.value.toString() === task.bounty);
  assert.equal(transfers.length, 1, 'Missing exact token refund to the original account');
  return { taskId: task.taskId, amount: task.bounty, poster: exercise.context.account,
    transactionHash: receipt.transactionHash, blockNumber: BigInt(receipt.blockNumber).toString(), blockHash: receipt.blockHash,
    gasUsed: BigInt(receipt.gasUsed).toString(), reason: 'NotHired' };
}

export async function finalizeRefunds({ provider, manifest, exercise, relayer, journalPath, environment }) {
  assert(['public BrainChain testnet', 'isolated local fork; no public-chain broadcast'].includes(environment));
  const report = originalEvidence('exercise', exercise);
  const initial = await inspectRefunds(provider, manifest, exercise);
  assert.notEqual(initial.plan.phase, 'waiting-for-chain-deadline', 'Chain deadline has not passed');
  const source = await sourceRecord();
  const hashes = await toolHashes();
  const relayerAddress = getAddress(await relayer.getAddress());
  const board = JSON.parse(await readFile(new URL('out/TaskBoard.sol/TaskBoard.json', prototype), 'utf8'));
  const boardABI = new Interface(board.abi);
  const profile = { version: 'brainchain.pq-refund-finalization.v1', environment, context: report.context,
    tasks: report.tasks, codeHashes: initial.state.codeHashes, toolHashes: hashes, limits };
  const identity = { chainId: '274630', relayer: relayerAddress, ownerKeyHash: initial.state.ownerKeyHash,
    board: report.context.board, token: report.context.token, sourceHash: source.sha256, sourceRevision: source.revision,
    profileHash: keccak256(toUtf8Bytes(JSON.stringify(profile))) };
  const transactions = [];
  await withDeploymentJournal(journalPath, identity, async journal => {
    for (const task of report.tasks) {
      const name = `refund-${task.taskId}`;
      if (!journal.hasStage(name)) {
        const current = await inspectRefunds(provider, manifest, exercise);
        if (current.state.tasks.find(value => value.taskId === task.taskId).status === '7') continue;
      }
      const data = boardABI.encodeFunctionData('finalize', [task.taskId]);
      const result = await journal.submit({ name, signer: relayer, to: report.context.board, data,
        expectedRuntimeHash: initial.state.codeHashes.board, limits,
        beforeBroadcast: async () => {
          await assertSourceUnchanged(source);
          assert.deepEqual(await toolHashes(), hashes, 'Refund tool changed before broadcast');
          const current = await inspectRefunds(provider, manifest, exercise);
          assert.equal(current.plan.phase, 'ready-to-finalize');
          assert.equal(current.state.tasks.find(value => value.taskId === task.taskId).status, '1', 'Task was finalized elsewhere; reconcile the prepared journal');
          await provider.send('eth_call', [{ from: relayerAddress, to: report.context.board, data },
            { blockHash: current.state.block.hash, requireCanonical: true }]);
        },
      });
      transactions.push(result);
    }
  });
  const final = await inspectRefunds(provider, manifest, exercise);
  assert.equal(final.plan.phase, 'ready-to-withdraw');
  const refunds = [];
  for (const task of report.tasks) refunds.push(await refundEvidence(provider, report, boardABI, task, final.state.block));
  const canonical = await provider.send('eth_getBlockByNumber', [toQuantity(BigInt(final.state.block.number)), false]);
  assert.equal(canonical?.hash?.toLowerCase(), final.state.block.hash.toLowerCase());
  await assertSourceUnchanged(source);
  assert.deepEqual(await toolHashes(), hashes);
  return json({ version: 'brainchain.pq-refund-finalization.v1', recordedAt: new Date().toISOString(), result: 'passed',
    environment, relayer: relayerAddress, prototypeSource: source, toolHashes: hashes, limits, transactions, refunds,
    state: final.state, withdrawal: final.plan,
    limitations: [
      'Permissionless TaskBoard timeout refunds only. No PQ root was unlocked and no withdrawal was signed or broadcast by this tool.',
      'Refunded tokens remain in the original account until a separately reviewed root withdrawal. Cumulative grant spending remains charged and the grant remains revoked.',
      'Other actors may finalize first; confirmed refunds are reconciled from canonical receipts and token events. A race after signing stops for journal reconciliation.',
      'RPC evidence is not finality or an independent security audit. Resume this phase with the same source and journal before any later root action.',
    ],
  });
}

async function main() {
  const { values } = parseArgs({ options: {
    deployment: { type: 'string', default: fileURLToPath(new URL('reports/deployment.json', prototype)) },
    exercise: { type: 'string', default: fileURLToPath(new URL('reports/exercise.json', prototype)) },
    send: { type: 'boolean', default: false }, out: { type: 'string' }, journal: { type: 'string' },
    'relayer-keystore': { type: 'string' }, 'relayer-password-file': { type: 'string' },
  } });
  assert(values.out, 'A fresh --out file is required');
  try { await lstat(values.out); throw new Error('Output already exists'); }
  catch (error) { if (error.code !== 'ENOENT') throw error; }
  const manifest = await readJson(values.deployment), exercise = await readJson(values.exercise);
  originalEvidence('deployment', manifest); originalEvidence('exercise', exercise);
  const core = await readJson(new URL('lib/brainchain/deployments/testnet.json', prototype));
  const provider = new JsonRpcProvider(core.rpc, undefined, { cacheTimeout: -1 });
  try {
    const inspection = await inspectRefunds(provider, manifest, exercise);
    if (!values.send) {
      assert(!values.journal && !values['relayer-keystore'] && !values['relayer-password-file'], 'Dry runs do not accept signing inputs');
      await writeJson(resolve(values.out), inspection);
      console.log(JSON.stringify({ mode: 'dry-run', phase: inspection.plan.phase, keysUnlocked: false, transactionsSent: false }));
      return;
    }
    assert.notEqual(inspection.plan.phase, 'waiting-for-chain-deadline', 'Chain deadline has not passed');
    for (const field of ['journal', 'relayer-keystore', 'relayer-password-file']) assert(values[field], `Missing ${field}`);
    const relayer = (await readRelayer(values['relayer-keystore'], values['relayer-password-file'])).connect(provider);
    const result = await finalizeRefunds({ provider, manifest, exercise, relayer, journalPath: values.journal, environment: 'public BrainChain testnet' });
    await writeJson(resolve(values.out), result);
    console.log(JSON.stringify({ result: result.result, tasks: result.refunds.map(value => value.taskId), rootWithdrawalSent: false }));
  } finally { provider.destroy(); }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch(() => {
    console.error('Refund finalization stopped. Preserve the journal and reconcile task state before retrying; no root withdrawal was authorized.');
    process.exitCode = 1;
  });
}
