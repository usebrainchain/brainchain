import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import test from 'node:test';
import { CONTEXT_VERSION, ENVELOPE_VERSION, REQUEST_VERSION, prepareIntent } from '../pq-agent/sdk/requests.mjs';
import { expandKey } from '../pq-agent/sdk/signer.mjs';
import { matchingEvents, verifyCycle, withdrawalIntent, withdrawalReceipt } from './verify-cycle.mjs';

const require = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { Interface, id } = require('ethers');
const deployment = JSON.parse(await readFile(new URL('../pq-agent/reports/deployment.json', import.meta.url)));
const exercise = JSON.parse(await readFile(new URL('../pq-agent/reports/exercise.json', import.meta.url)));
const accountABI = new Interface([
  'function withdraw(address to,uint256 amount,uint256 nonce,uint64 expiry,bytes key,bytes signature)',
  'event Withdrawn(address indexed to,uint256 amount)',
]);
const tokenABI = new Interface(['event Transfer(address indexed from,address indexed to,uint256 value)']);
const account = exercise.context.account, token = exercise.context.token, recipient = exercise.run.recipient;
const other = '0x0000000000000000000000000000000000000042';
const amount = 20_000_000n;
const trusted = { version: CONTEXT_VERSION, suite: 'ML-DSA-65', ...exercise.context, ownerKeyHash: deployment.owner.expandedKeyHash };

function unsignedEnvelope() {
  const request = {
    version: REQUEST_VERSION, suite: 'ML-DSA-65', context: structuredClone(exercise.context), action: 'withdraw',
    parameters: { to: recipient, amount: String(amount), nonce: '3', expiry: String(BigInt(exercise.run.deadline) + 3600n) },
  };
  const prepared = prepareIntent(request, trusted, 0);
  const signature = '0x' + '00'.repeat(3309);
  return {
    version: ENVELOPE_VERSION, request, digest: prepared.digest, publicKey: deployment.owner.publicKey, signature,
    transaction: { chainId: '274630', to: account, value: '0',
      data: accountABI.encodeFunctionData('withdraw', [...prepared.args, expandKey(deployment.owner.publicKey), signature]) },
  };
}

function log(address, abi, event, args) {
  return { address, ...abi.encodeEventLog(abi.getEvent(event), args) };
}

function minedWithdrawal() {
  const expected = unsignedEnvelope().transaction;
  const receipt = {
    status: '0x1', transactionHash: id('cycle withdrawal transaction'), blockHash: id('cycle withdrawal block'),
    blockNumber: '0x100', transactionIndex: '0x2', from: recipient, to: account,
    logs: [log(token, tokenABI, 'Transfer', [account, recipient, amount]), log(account, accountABI, 'Withdrawn', [recipient, amount])],
  };
  const transaction = { hash: receipt.transactionHash, blockHash: receipt.blockHash, blockNumber: receipt.blockNumber,
    transactionIndex: receipt.transactionIndex, from: recipient, to: account, value: '0x0', chainId: '0x430c6', input: expected.data };
  return { receipt, transaction, expected };
}

function check(fixture) {
  return withdrawalReceipt(fixture.receipt, fixture.transaction, fixture.expected, exercise, accountABI);
}

test('published evidence pins reject coordinated recipient, account and task substitutions', () => {
  for (const change of [
    (d, e) => { d.relayer = other; e.run.recipient = other; },
    (d, e) => { d.account.address = other; e.context.account = other; },
    (_d, e) => { e.tasks[0].taskId = '561'; },
    (d) => { d.owner.publicKeyHash = id('substituted root'); },
  ]) {
    const d = structuredClone(deployment), e = structuredClone(exercise);
    change(d, e);
    assert.throws(() => withdrawalIntent(unsignedEnvelope(), d, e));
  }
});

test('the exact public root and digest do not authenticate a forged signature', async () => {
  assert.throws(() => withdrawalIntent(unsignedEnvelope(), deployment, exercise), /Invalid intent signature/);
  const classical = unsignedEnvelope(); classical.signature = '0x' + '00'.repeat(65);
  assert.throws(() => withdrawalIntent(classical, deployment, exercise), /Invalid intent signature/);
  const wrongDigest = unsignedEnvelope(); wrongDigest.digest = id('another intent');
  assert.throws(() => withdrawalIntent(wrongDigest, deployment, exercise), /digest mismatch/);
  let calls = 0;
  const provider = { send: async () => { calls++; throw new Error('RPC must not be used for unauthenticated input'); } };
  await assert.rejects(() => verifyCycle(provider, deployment, exercise, unsignedEnvelope(), id('transaction')), /Invalid intent signature/);
  assert.equal(calls, 0);
});

test('withdrawal scope excludes different actions, domains, recipients, amounts and root nonces', () => {
  for (const change of [
    e => { e.request.action = 'revoke'; },
    e => { e.request.context.chainId = '1'; },
    e => { e.request.context.account = other; },
    e => { e.request.context.board = other; },
    e => { e.request.context.token = other; },
    e => { e.request.parameters.to = other; },
    e => { e.request.parameters.amount = '21000000'; },
    e => { e.request.parameters.nonce = '4'; },
  ]) {
    const envelope = unsignedEnvelope(); change(envelope);
    assert.throws(() => withdrawalIntent(envelope, deployment, exercise), error => !/Invalid intent signature/.test(error.message));
  }
});

test('a successful receipt matches the exact expected calldata and both value-transfer events', () => {
  const fixture = minedWithdrawal();
  fixture.receipt.logs.unshift(log(other, tokenABI, 'Transfer', [account, recipient, amount]));
  fixture.receipt.logs.push(log(other, accountABI, 'Withdrawn', [recipient, amount]));
  fixture.receipt.logs.push({ address: account, topics: [id('unrelated event')], data: '0x' });
  assert.doesNotThrow(() => check(fixture));
  assert.equal(matchingEvents(fixture.receipt, account, accountABI, 'Withdrawn').length, 1);
});

test('receipt and mined transaction identity cannot be mixed across transactions or chains', () => {
  for (const change of [
    f => { f.receipt.status = '0x0'; },
    f => { f.transaction.hash = id('another transaction'); },
    f => { f.transaction.blockHash = id('another block'); },
    f => { f.transaction.blockNumber = '0x101'; },
    f => { f.transaction.transactionIndex = '0x3'; },
    f => { f.transaction.from = other; },
    f => { f.receipt.from = other; },
    f => { f.transaction.to = other; },
    f => { f.receipt.to = other; },
    f => { f.transaction.value = '0x1'; },
    f => { f.transaction.chainId = '0x1'; },
    f => { f.transaction.input += '00'; },
  ]) {
    const fixture = minedWithdrawal(); change(fixture);
    assert.throws(() => check(fixture));
  }
});

test('withdrawal and token events must be unique and pay the exact original recipient', () => {
  const withdrawal = (to = recipient, value = amount) => log(account, accountABI, 'Withdrawn', [to, value]);
  const transfer = (from = account, to = recipient, value = amount) => log(token, tokenABI, 'Transfer', [from, to, value]);
  for (const logs of [
    [transfer()], [withdrawal()],
    [transfer(), withdrawal(), withdrawal()], [transfer(), transfer(), withdrawal()],
    [transfer(), withdrawal(other)], [transfer(), withdrawal(recipient, amount - 1n)],
    [transfer(other), withdrawal()], [transfer(account, other), withdrawal()],
    [transfer(account, recipient, amount + 1n), withdrawal()],
    [log(other, tokenABI, 'Transfer', [account, recipient, amount]), withdrawal()],
    [transfer(), log(other, accountABI, 'Withdrawn', [recipient, amount])],
    [transfer(), transfer(account, other, 1n), withdrawal()],
  ]) {
    const fixture = minedWithdrawal(); fixture.receipt.logs = logs;
    assert.throws(() => check(fixture));
  }
});
