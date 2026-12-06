import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { verifyAccount, loadVerificationArtifacts } from '../pq-agent/sdk/account-verification.mjs';
import { assertSourceUnchanged, sourceRecord } from '../pq-agent/sdk/provenance.mjs';
import { CONTEXT_VERSION, REQUEST_VERSION, prepareIntent } from '../pq-agent/sdk/requests.mjs';
import { publicReport } from '../pq-agent/scripts/export-evidence.mjs';
import { readJson, writeJson } from '../pq-agent/scripts/input.mjs';

const require = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { JsonRpcProvider, Interface, getAddress, toQuantity } = require('ethers');
const prototype = new URL('../pq-agent/', import.meta.url);
const amount = 20_000_000n;
const evidence = Object.freeze({
  bundle: 'a898d6efac17dc6663e5511684aaed5c743dea49e97c5b64bc3c4f54377badef',
  deployment: '966f1d20ab9191847a101bb97b34ec9531fec63bc7131e949b6114bb1fc42c7c',
  exercise: 'a2212cdaa8796cf76ca446f821e64b0bdaaea3fac5f04a12e51e46546b937e5c',
});
const tokenABI = new Interface(['function balanceOf(address) view returns (uint256)', 'function allowance(address,address) view returns (uint256)']);
const json = value => JSON.parse(JSON.stringify(value, (_, item) => typeof item === 'bigint' ? item.toString() : item));
const sha256 = value => createHash('sha256').update(value).digest('hex');

export function originalEvidence(kind, value) {
  assert(['deployment', 'exercise'].includes(kind));
  const report = publicReport(kind, value);
  assert.equal(sha256(JSON.stringify(report, null, 2) + '\n'), evidence[kind], 'Input differs from the published milestone bundle');
  return report;
}

export function refundPlan(exercise, state, now = Math.floor(Date.now() / 1000)) {
  const report = originalEvidence('exercise', exercise);
  assert.equal(report.tasks.length, 2, 'Expected the two-task milestone');
  assert.equal(new Set(report.tasks.map(task => task.taskId)).size, 2);
  assert.equal(report.final.ownerNonce, '3');
  assert.equal(report.final.withdrawn, '80000000');
  assert.equal(report.final.postedBounties, amount.toString());
  assert.deepEqual(state.context, report.context, 'Account context changed');
  assert.equal(state.ownerNonce, '3', 'Root nonce changed; reconcile root actions first');
  assert.equal(state.allowance, '0', 'Unexpected TaskBoard allowance');
  assert.equal(state.delegation.revoked, true, 'Milestone grant is no longer revoked');
  assert.equal(state.delegation.nonce, '2');
  assert.equal(state.delegation.spent, amount.toString(), 'Grant spending changed');
  assert.equal(state.tasks.length, 2);
  assert(Number.isSafeInteger(now) && now > 0);
  let latestDeadline = 0n;
  for (let index = 0; index < report.tasks.length; index++) {
    const expected = report.tasks[index], task = state.tasks[index];
    for (const field of ['taskId', 'poster', 'bounty', 'deadline', 'briefHash']) {
      assert.equal(task[field], expected[field], `Task ${field} differs from the original exercise`);
    }
    assert.equal(task.poster, report.context.account);
    assert.equal(task.bounty, '10000000');
    assert.equal(task.delegationId, report.run.delegationId, 'Task belongs to another grant');
    assert(['1', '7'].includes(task.status), 'Task left the unfilled/refunded workflow; inspect settlement separately');
    latestDeadline = BigInt(task.deadline) > latestDeadline ? BigInt(task.deadline) : latestDeadline;
  }
  const pending = state.tasks.filter(task => task.status === '1').map(task => task.taskId);
  const afterDeadline = BigInt(state.block.timestamp) > latestDeadline;
  const phase = pending.length ? (afterDeadline ? 'ready-to-finalize' : 'waiting-for-chain-deadline') : 'ready-to-withdraw';
  const plan = {
    phase, pendingTasks: pending, refundableAmount: amount.toString(), earliestChainTimestamp: (latestDeadline + 1n).toString(),
    hostTimePastDeadline: BigInt(now) > latestDeadline, recipient: report.run.recipient,
    keysUnlocked: false, transactionsSent: false,
  };
  if (pending.length) return plan;
  assert(BigInt(state.accountBalance) >= amount, 'Refunds are not available in the original account');
  const trusted = { version: CONTEXT_VERSION, suite: 'ML-DSA-65', ...report.context, ownerKeyHash: state.ownerKeyHash };
  const reference = BigInt(now) > BigInt(state.block.timestamp) ? BigInt(now) : BigInt(state.block.timestamp);
  const request = {
    version: REQUEST_VERSION, suite: 'ML-DSA-65', context: report.context, action: 'withdraw',
    parameters: { to: report.run.recipient, amount: amount.toString(), nonce: '3', expiry: (reference + 3600n).toString() },
  };
  return { ...plan, request, trusted, digest: prepareIntent(request, trusted, now).digest,
    remainingAccountBalance: (BigInt(state.accountBalance) - amount).toString() };
}

export async function inspectRefunds(provider, manifest, exercise) {
  const inspectorSha256 = sha256(await readFile(fileURLToPath(import.meta.url)));
  const source = await sourceRecord();
  const deployment = originalEvidence('deployment', manifest), report = originalEvidence('exercise', exercise);
  assert.equal(deployment.relayer, report.run.recipient);
  assert.equal(deployment.prototypeSource.sha256, report.prototypeSource.sha256);
  assert.equal(source.sha256, report.prototypeSource.sha256, 'Prototype source differs from the public exercise');
  const artifacts = await loadVerificationArtifacts();
  const verified = await verifyAccount(provider, manifest, artifacts);
  assert.deepEqual(verified.context, report.context);
  assert.deepEqual(verified.codeHashes, report.codeHashes, 'Deployed code differs from exercise evidence');
  assert.equal(verified.ownerPublicKeyHash, report.run.ownerPublicKeyHash);
  const accountABI = new Interface(artifacts.account.abi);
  const board = JSON.parse(await readFile(new URL('out/TaskBoard.sol/TaskBoard.json', prototype), 'utf8'));
  const boardABI = new Interface(board.abi);
  const call = async (abi, to, method, args = []) => abi.decodeFunctionResult(method,
    await provider.send('eth_call', [{ to, data: abi.encodeFunctionData(method, args) }, verified.blockTag]));
  const delegation = await call(accountABI, verified.context.account, 'delegations', [report.run.delegationId]);
  const tasks = [];
  for (const task of report.tasks) {
    const [current] = await call(boardABI, verified.context.board, 'get', [task.taskId]);
    const [delegationId] = await call(accountABI, verified.context.account, 'posted', [task.taskId]);
    tasks.push(json({ taskId: task.taskId, poster: getAddress(current.poster), bounty: current.bounty,
      deadline: current.deadline, briefHash: current.briefHash, status: current.status, delegationId }));
  }
  const [balance] = await call(tokenABI, verified.context.token, 'balanceOf', [verified.context.account]);
  const [allowance] = await call(tokenABI, verified.context.token, 'allowance', [verified.context.account, verified.context.board]);
  const state = json({ context: verified.context, block: verified.block, codeHashes: verified.codeHashes,
    ownerKeyHash: verified.ownerKeyHash, ownerNonce: verified.ownerNonce, accountBalance: balance, allowance,
    delegation: { revoked: delegation.revoked, nonce: delegation.nonce, spent: delegation.spent }, tasks });
  const plan = refundPlan(exercise, state);
  const canonical = await provider.send('eth_getBlockByNumber', [toQuantity(BigInt(verified.block.number)), false]);
  assert.equal(canonical?.hash?.toLowerCase(), verified.block.hash.toLowerCase(), 'Inspection block changed');
  assert.equal(BigInt(await provider.send('eth_chainId', [])), 274630n);
  await assertSourceUnchanged(source);
  assert.equal(sha256(await readFile(fileURLToPath(import.meta.url))), inspectorSha256, 'Inspector changed during the read');
  return {
    version: 'brainchain.pq-refund-inspection.v1', recordedAt: new Date().toISOString(), state, plan,
    source: { prototype: source, inspectorSha256, evidence: { ...evidence, encoding: 'SHA-256 of exact public exported JSON with two-space indentation and final newline' } },
    limitations: [
      'Read-only RPC observation at a canonical block, not a transaction, finality proof or independent audit.',
      'Only the two unfilled tasks from the initial public experiment are supported. Other task states or root activity stop inspection.',
      'A later withdrawal requires fresh state verification and separately reviewed PQ root authorization. Extra account tokens are excluded.',
      'An idle chain can have an old head even after the host clock passes the deadline; host time alone cannot authorize settlement.',
    ],
  };
}

async function main() {
  const { values } = parseArgs({ options: {
    deployment: { type: 'string', default: fileURLToPath(new URL('reports/deployment.json', prototype)) },
    exercise: { type: 'string', default: fileURLToPath(new URL('reports/exercise.json', prototype)) },
    out: { type: 'string' },
  } });
  assert(values.out, 'A fresh --out file is required');
  const core = await readJson(new URL('lib/brainchain/deployments/testnet.json', prototype));
  const manifest = await readJson(values.deployment), exercise = await readJson(values.exercise);
  assert.equal(getAddress(manifest.board), getAddress(core.contracts.TaskBoard));
  assert.equal(getAddress(manifest.token), getAddress(core.contracts.TestUSDG));
  const provider = new JsonRpcProvider(core.rpc, undefined, { cacheTimeout: -1 });
  try {
    const result = await inspectRefunds(provider, manifest, exercise);
    await writeJson(resolve(values.out), result);
    console.log(JSON.stringify({ phase: result.plan.phase, pendingTasks: result.plan.pendingTasks,
      earliestChainTimestamp: result.plan.earliestChainTimestamp, keysUnlocked: false, transactionsSent: false }));
  } finally { provider.destroy(); }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch(() => {
    console.error('Refund inspection stopped. Check source, deployment, task state and the fresh output path; no key was unlocked or transaction sent.');
    process.exitCode = 1;
  });
}
