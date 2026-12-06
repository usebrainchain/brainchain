import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import { originalEvidence, refundPlan } from './inspect.mjs';

const exercise = JSON.parse(await readFile(new URL('../pq-agent/reports/exercise.json', import.meta.url)));
const deployment = JSON.parse(await readFile(new URL('../pq-agent/reports/deployment.json', import.meta.url)));
const deadline = Number(exercise.run.deadline);
const state = () => ({
  context: structuredClone(exercise.context), block: { timestamp: String(deadline) },
  ownerKeyHash: deployment.owner.expandedKeyHash, ownerNonce: '3', accountBalance: '0', allowance: '0',
  delegation: { revoked: true, nonce: '2', spent: '20000000' },
  tasks: exercise.tasks.map(({ taskId, poster, bounty, deadline, briefHash }) => ({
    taskId, poster, bounty, deadline, briefHash, status: '1', delegationId: exercise.run.delegationId,
  })),
});

test('host time never substitutes for the chain settlement deadline', () => {
  const observed = state();
  const plan = refundPlan(exercise, observed, deadline + 7200);
  assert.equal(plan.hostTimePastDeadline, true);
  assert.equal(plan.phase, 'waiting-for-chain-deadline');
  assert.equal(plan.request, undefined);
  observed.block.timestamp = String(deadline + 1);
  assert.equal(refundPlan(exercise, observed, deadline + 7200).phase, 'ready-to-finalize');
});

test('recipient and deployment substitutions cannot rewrite the published evidence', () => {
  const changed = structuredClone(exercise);
  changed.run.recipient = '0x0000000000000000000000000000000000000042';
  assert.throws(() => refundPlan(changed, state(), deadline), /published milestone bundle/);
  const changedDeployment = structuredClone(deployment);
  changedDeployment.relayer = changed.run.recipient;
  assert.throws(() => originalEvidence('deployment', changedDeployment), /published milestone bundle/);
  changed.tasks[0].taskId = '561';
  assert.throws(() => refundPlan(changed, state(), deadline), /published milestone bundle/);
});

test('a later root action or changed delegation prevents preparing a withdrawal', () => {
  for (const change of [
    value => { value.ownerNonce = '4'; },
    value => { value.delegation.revoked = false; },
    value => { value.delegation.spent = '21000000'; },
    value => { value.delegation.nonce = '3'; },
    value => { value.allowance = '1'; },
  ]) {
    const observed = state(); change(observed);
    assert.throws(() => refundPlan(exercise, observed, deadline));
  }
});

test('changed task identity or active settlement cannot enter the refund workflow', () => {
  for (const change of [
    value => { value.tasks[0].poster = exercise.run.recipient; },
    value => { value.tasks[0].bounty = '20000000'; },
    value => { value.tasks[0].briefHash = '0x' + '11'.repeat(32); },
    value => { value.tasks[0].delegationId = '0x' + '22'.repeat(32); },
    value => { value.tasks[0].status = '2'; },
    value => { value.tasks[0].status = '6'; },
    value => { value.context.account = exercise.run.recipient; },
  ]) {
    const observed = state(); change(observed);
    assert.throws(() => refundPlan(exercise, observed, deadline));
  }
});

test('partial refunds cannot create a root withdrawal request', () => {
  const observed = state();
  observed.tasks[0].status = '7'; observed.accountBalance = '10000000';
  observed.block.timestamp = String(deadline + 1);
  const plan = refundPlan(exercise, observed, deadline + 1);
  assert.equal(plan.phase, 'ready-to-finalize');
  assert.deepEqual(plan.pendingTasks, [exercise.tasks[1].taskId]);
  assert.equal(plan.request, undefined);
});

test('withdrawal returns exactly the exercised escrow and excludes unsolicited tokens', () => {
  const observed = state();
  observed.tasks.forEach(task => { task.status = '7'; });
  observed.accountBalance = '21000000'; observed.block.timestamp = String(deadline + 1);
  const plan = refundPlan(exercise, observed, deadline + 1);
  assert.equal(plan.phase, 'ready-to-withdraw');
  assert.deepEqual(plan.request.parameters, { to: exercise.run.recipient, amount: '20000000', nonce: '3', expiry: String(deadline + 3601) });
  assert.deepEqual(plan.request.context, exercise.context);
  assert.equal(plan.trusted.ownerKeyHash, deployment.owner.expandedKeyHash);
  assert.equal(plan.remainingAccountBalance, '1000000');
  observed.accountBalance = '19999999';
  assert.throws(() => refundPlan(exercise, observed, deadline + 1));
});
