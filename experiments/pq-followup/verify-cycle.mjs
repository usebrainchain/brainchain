import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { lstat, readFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { loadVerificationArtifacts, verifyAccount } from '../pq-agent/sdk/account-verification.mjs';
import { assertSourceUnchanged, sourceRecord } from '../pq-agent/sdk/provenance.mjs';
import { CONTEXT_VERSION, verifyIntent } from '../pq-agent/sdk/requests.mjs';
import { readJson, writeJson } from '../pq-agent/scripts/input.mjs';
import { originalEvidence } from './inspect.mjs';

const require = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { JsonRpcProvider, Interface, getAddress, isHexString, toQuantity } = require('ethers');
const prototype = new URL('../pq-agent/', import.meta.url);
const tokenABI = new Interface([
  'function balanceOf(address) view returns (uint256)',
  'function allowance(address,address) view returns (uint256)',
  'event Transfer(address indexed from,address indexed to,uint256 value)',
]);
const sha256 = value => createHash('sha256').update(value).digest('hex');
const json = value => JSON.parse(JSON.stringify(value, (_, item) => typeof item === 'bigint' ? item.toString() : item));

export function withdrawalIntent(envelope, deployment, exercise) {
  const manifest = originalEvidence('deployment', deployment), report = originalEvidence('exercise', exercise);
  assert.equal(envelope?.request?.action, 'withdraw');
  assert.deepEqual(envelope.request.context, report.context);
  const { to, amount, nonce } = envelope.request.parameters;
  assert.equal(to, report.run.recipient, 'Withdrawal recipient differs from the original relayer');
  assert.equal(amount, '20000000', 'Only the original 20-token escrow is in scope');
  assert.equal(nonce, '3', 'Unexpected root nonce');
  const trusted = { version: CONTEXT_VERSION, suite: 'ML-DSA-65', ...report.context, ownerKeyHash: manifest.owner.expandedKeyHash };
  return verifyIntent(envelope, trusted, 0);
}

export function matchingEvents(receipt, address, abi, name) {
  return receipt.logs.filter(log => getAddress(log.address) === address)
    .map(log => { try { return abi.parseLog(log); } catch { return null; } })
    .filter(log => log?.name === name);
}

export function withdrawalReceipt(receipt, transaction, expected, exercise, accountABI) {
  assert.equal(receipt.status, '0x1', 'Withdrawal was not successful');
  assert.equal(transaction.hash, receipt.transactionHash);
  assert.equal(transaction.blockHash, receipt.blockHash);
  assert.equal(transaction.blockNumber, receipt.blockNumber);
  assert.equal(transaction.transactionIndex, receipt.transactionIndex);
  assert.equal(getAddress(transaction.from), exercise.run.recipient);
  assert.equal(getAddress(receipt.from), exercise.run.recipient);
  assert.equal(getAddress(transaction.to), expected.to);
  assert.equal(getAddress(receipt.to), expected.to);
  assert.equal(BigInt(transaction.value), 0n);
  assert.equal(BigInt(transaction.chainId), 274630n);
  assert.equal(transaction.input, expected.data.toLowerCase(), 'Mined calldata differs from the signed PQ intent');
  const withdrawals = matchingEvents(receipt, expected.to, accountABI, 'Withdrawn');
  assert.equal(withdrawals.length, 1);
  assert.equal(getAddress(withdrawals[0].args.to), exercise.run.recipient);
  assert.equal(withdrawals[0].args.amount, 20_000_000n);
  const transfers = matchingEvents(receipt, exercise.context.token, tokenABI, 'Transfer')
    .filter(event => getAddress(event.args.from) === expected.to);
  assert.equal(transfers.length, 1);
  assert.equal(getAddress(transfers[0].args.to), exercise.run.recipient);
  assert.equal(transfers[0].args.value, 20_000_000n);
}

export async function verifyCycle(provider, deployment, exercise, envelope, transactionHash) {
  assert(isHexString(transactionHash, 32));
  const source = await sourceRecord();
  const verifierSha256 = sha256(await readFile(fileURLToPath(import.meta.url)));
  const report = originalEvidence('exercise', exercise);
  const expected = withdrawalIntent(envelope, deployment, exercise);
  assert.equal(source.sha256, report.prototypeSource.sha256);
  const artifacts = await loadVerificationArtifacts();
  const verified = await verifyAccount(provider, deployment, artifacts);
  assert.deepEqual(verified.context, report.context);
  assert.deepEqual(verified.codeHashes, report.codeHashes);
  assert.equal(verified.ownerPublicKeyHash, report.run.ownerPublicKeyHash);
  assert.equal(verified.ownerNonce, '4', 'Unexpected root activity after the refund withdrawal');
  const accountABI = new Interface(artifacts.account.abi);
  const boardABI = new Interface(JSON.parse(await readFile(new URL('out/TaskBoard.sol/TaskBoard.json', prototype), 'utf8')).abi);
  const call = async (abi, to, method, args = [], tag = verified.blockTag) => abi.decodeFunctionResult(method,
    await provider.send('eth_call', [{ to, data: abi.encodeFunctionData(method, args) }, tag]));
  const canonicalReceipt = async hash => {
    const receipt = await provider.send('eth_getTransactionReceipt', [hash]);
    assert.equal(receipt?.status, '0x1');
    assert.equal(receipt.transactionHash, hash);
    assert(BigInt(receipt.blockNumber) <= BigInt(verified.block.number));
    const block = await provider.send('eth_getBlockByNumber', [receipt.blockNumber, false]);
    assert.equal(block?.hash, receipt.blockHash, 'Receipt block is no longer canonical');
    return { receipt, block };
  };
  const { receipt, block } = await canonicalReceipt(transactionHash);
  assert(BigInt(block.timestamp) <= BigInt(envelope.request.parameters.expiry));
  const transaction = await provider.send('eth_getTransactionByHash', [transactionHash]);
  withdrawalReceipt(receipt, transaction, expected, report, accountABI);
  const originalTransfers = [];
  for (const [name, from, to, amount] of [
    ['fund-account', report.run.recipient, report.context.account, 100_000_000n],
    ['withdraw', report.context.account, report.run.recipient, 80_000_000n],
  ]) {
    const original = report.transactions.find(item => item.name === name);
    assert(original, 'Missing original transfer record');
    const observed = await canonicalReceipt(original.transactionHash);
    assert(BigInt(observed.receipt.blockNumber) < BigInt(receipt.blockNumber));
    const transfers = matchingEvents(observed.receipt, report.context.token, tokenABI, 'Transfer')
      .filter(event => getAddress(event.args.from) === from && getAddress(event.args.to) === to && event.args.value === amount);
    assert.equal(transfers.length, 1, 'Original transfer no longer matches the published experiment');
    if (name === 'withdraw') {
      const events = matchingEvents(observed.receipt, report.context.account, accountABI, 'Withdrawn');
      assert.equal(events.length, 1); assert.equal(getAddress(events[0].args.to), to); assert.equal(events[0].args.amount, amount);
    }
    originalTransfers.push({ name, transactionHash: original.transactionHash, from, to, amount,
      blockNumber: BigInt(observed.receipt.blockNumber).toString(), blockHash: observed.receipt.blockHash });
  }
  const refunds = [];
  for (const task of report.tasks) {
    const [current] = await call(boardABI, report.context.board, 'get', [task.taskId]);
    for (const field of ['bounty', 'deadline', 'briefHash']) assert.equal(current[field].toString(), task[field]);
    assert.equal(getAddress(current.poster), report.context.account);
    assert.equal(current.status, 7n);
    const [grant] = await call(accountABI, report.context.account, 'posted', [task.taskId]);
    assert.equal(grant, report.run.delegationId);
    const posted = await canonicalReceipt(task.transactionHash);
    const logs = await provider.send('eth_getLogs', [{ address: report.context.board,
      fromBlock: posted.receipt.blockNumber, toBlock: receipt.blockNumber,
      topics: boardABI.encodeFilterTopics('BountyRefunded', [task.taskId, report.context.account]) }]);
    assert.equal(logs.length, 1);
    const refunded = await canonicalReceipt(logs[0].transactionHash);
    assert(BigInt(refunded.block.timestamp) > BigInt(task.deadline));
    assert(BigInt(refunded.receipt.blockNumber) < BigInt(receipt.blockNumber)
      || (refunded.receipt.blockNumber === receipt.blockNumber
        && BigInt(refunded.receipt.transactionIndex) < BigInt(receipt.transactionIndex)), 'Refund did not precede withdrawal');
    const events = matchingEvents(refunded.receipt, report.context.board, boardABI, 'BountyRefunded')
      .filter(event => event.args.id.toString() === task.taskId);
    assert.equal(events.length, 1);
    assert.equal(getAddress(events[0].args.poster), report.context.account);
    assert.equal(events[0].args.amount.toString(), task.bounty);
    assert.equal(events[0].args.reason, 0n);
    const transfers = matchingEvents(refunded.receipt, report.context.token, tokenABI, 'Transfer').filter(event =>
      getAddress(event.args.from) === report.context.board && getAddress(event.args.to) === report.context.account
      && event.args.value.toString() === task.bounty);
    assert.equal(transfers.length, 1);
    refunds.push({ taskId: task.taskId, amount: task.bounty, transactionHash: refunded.receipt.transactionHash,
      blockNumber: BigInt(refunded.receipt.blockNumber).toString(), blockHash: refunded.receipt.blockHash, reason: 'NotHired' });
  }
  const delegation = await call(accountABI, report.context.account, 'delegations', [report.run.delegationId]);
  assert.equal(delegation.revoked, true); assert.equal(delegation.nonce, 2n); assert.equal(delegation.spent, 20_000_000n);
  const [balance] = await call(tokenABI, report.context.token, 'balanceOf', [report.context.account]);
  const [allowance] = await call(tokenABI, report.context.token, 'allowance', [report.context.account, report.context.board]);
  assert.equal(allowance, 0n);
  const [afterWithdrawal] = await call(tokenABI, report.context.token, 'balanceOf', [report.context.account], { blockHash: receipt.blockHash, requireCanonical: true });
  assert.equal(balance, afterWithdrawal, 'Balance changed after withdrawal; reconcile later activity');
  for (const observed of [verified.block, ...originalTransfers, ...refunds, { number: BigInt(receipt.blockNumber).toString(), hash: receipt.blockHash }]) {
    const canonical = await provider.send('eth_getBlockByNumber', [toQuantity(BigInt(observed.number ?? observed.blockNumber)), false]);
    assert.equal(canonical?.hash, observed.hash ?? observed.blockHash);
  }
  assert.equal(BigInt(await provider.send('eth_chainId', [])), 274630n);
  await assertSourceUnchanged(source);
  assert.equal(sha256(await readFile(fileURLToPath(import.meta.url))), verifierSha256);
  return json({ version: 'brainchain.pq-refund-cycle.v1', recordedAt: new Date().toISOString(), result: 'passed',
    environment: 'public BrainChain testnet', prototypeSource: source, verifierSha256,
    context: verified.context, codeHashes: verified.codeHashes, block: verified.block, authorization: envelope,
    originalTransfers, refunds, withdrawal: { transactionHash, blockNumber: BigInt(receipt.blockNumber), blockHash: receipt.blockHash,
      amount: '20000000', recipient: report.run.recipient, gasUsed: BigInt(receipt.gasUsed), effectiveGasPrice: BigInt(receipt.effectiveGasPrice),
      grossFeeWei: BigInt(receipt.gasUsed) * BigInt(receipt.effectiveGasPrice) },
    final: { ownerNonce: verified.ownerNonce, accountBalance: balance, allowance,
      delegation: { revoked: delegation.revoked, nonce: delegation.nonce, spent: delegation.spent },
      taskIds: report.tasks.map(task => task.taskId), taskStatus: 'Refunded',
      returnedTotal: '100000000', originalEscrowRemaining: '0' },
    limitations: ['RPC observations and receipts establish this experiment at the recorded canonical blocks, not finality or an independent audit.',
      'Signed authorization is public. This verifier never reads private keys or sends transactions.',
      'Revocation remains per grant. Refunds do not reset cumulative grant spending or add recovery to the immutable root.'] });
}

async function main() {
  const { values } = parseArgs({ options: {
    deployment: { type: 'string', default: fileURLToPath(new URL('reports/deployment.json', prototype)) },
    exercise: { type: 'string', default: fileURLToPath(new URL('reports/exercise.json', prototype)) },
    envelope: { type: 'string' }, transaction: { type: 'string' }, out: { type: 'string' },
  } });
  for (const field of ['envelope', 'transaction', 'out']) assert(values[field], `Missing ${field}`);
  try { await lstat(values.out); throw new Error('Output already exists'); }
  catch (error) { if (error.code !== 'ENOENT') throw error; }
  const deployment = await readJson(values.deployment), exercise = await readJson(values.exercise), envelope = await readJson(values.envelope);
  withdrawalIntent(envelope, deployment, exercise);
  const core = await readJson(new URL('lib/brainchain/deployments/testnet.json', prototype));
  const provider = new JsonRpcProvider(core.rpc, undefined, { cacheTimeout: -1 });
  try {
    const result = await verifyCycle(provider, deployment, exercise, envelope, values.transaction);
    await writeJson(resolve(values.out), result);
    console.log(JSON.stringify({ result: result.result, final: result.final }));
  } finally { provider.destroy(); }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch(() => { console.error('Settlement verification stopped. Reconcile the signed intent, canonical receipts and account state; no transaction was sent.'); process.exitCode = 1; });
}
