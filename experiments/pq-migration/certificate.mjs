import assert from 'node:assert/strict';
import { createRequire } from 'node:module';
import { expandKey, verifySignature } from '../pq-agent/sdk/signer.mjs';
import { authorizeDigest } from '../pq-agent/sdk/intents.mjs';

const requireAgent = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { AbiCoder, ZeroAddress, ZeroHash, getAddress, id, isHexString, keccak256, toUtf8Bytes } = requireAgent('ethers');
const coder = AbiCoder.defaultAbiCoder();
export const VERSION = 'brainchain.local-account-migration.v1';
const domain = id('BrainchainLocalAccountMigrationV1_MLDSA65_OffchainCertificate');

function fields(value, names, label) {
  assert(value && typeof value === 'object' && !Array.isArray(value), `Invalid ${label}`);
  assert.deepEqual(Object.keys(value).sort(), names.split(' ').sort(), `Unexpected ${label} fields`);
}

function uint(value) {
  assert(typeof value === 'string' && /^(0|[1-9][0-9]*)$/.test(value) && BigInt(value) < 1n << 256n, 'Invalid unsigned decimal');
  return BigInt(value);
}

function hash(value) {
  assert(isHexString(value, 32) && value === value.toLowerCase() && value !== ZeroHash, 'Invalid hash');
}

function address(value) {
  assert.equal(getAddress(value), value, 'Expected checksummed address');
  assert.notEqual(value, ZeroAddress, 'Zero address');
}

function account(value) {
  fields(value, 'address publicKey publicKeyHash keyHash codeHash verifier verifierCodeHash helper helperCodeHash creationBlock ownerNonce', 'account');
  for (const key of ['address', 'verifier', 'helper']) address(value[key]);
  for (const key of ['publicKeyHash', 'keyHash', 'codeHash', 'verifierCodeHash', 'helperCodeHash']) hash(value[key]);
  const expanded = expandKey(value.publicKey);
  assert.equal(keccak256(value.publicKey), value.publicKeyHash, 'Public key hash mismatch');
  assert.equal(keccak256(expanded), value.keyHash, 'Expanded root hash mismatch');
  uint(value.creationBlock); uint(value.ownerNonce);
}

function grant(value) {
  fields(value, 'id keyHash perPostCap totalCap spent validAfter validUntil nonce revoked', 'grant');
  hash(value.id); hash(value.keyHash);
  for (const key of ['perPostCap', 'totalCap', 'spent', 'validAfter', 'validUntil', 'nonce']) uint(value[key]);
  assert(typeof value.revoked === 'boolean', 'Invalid revoked flag');
  assert(uint(value.perPostCap) > 0n && uint(value.totalCap) >= uint(value.perPostCap), 'Invalid caps');
  assert(uint(value.spent) <= uint(value.totalCap) && uint(value.validUntil) > uint(value.validAfter), 'Invalid grant state');
}

function canonical(value) {
  if (Array.isArray(value)) return `[${value.map(canonical).join(',')}]`;
  if (value && typeof value === 'object') return `{${Object.keys(value).sort().map(key => `${JSON.stringify(key)}:${canonical(value[key])}`).join(',')}}`;
  return JSON.stringify(value);
}

export function migrationDigest(plan) {
  fields(plan, 'version suite chainId migrationId deadline snapshot board token oldAccount newAccount grants tasks balances transfer newGrant worker', 'migration plan');
  assert.equal(plan.version, VERSION);
  assert.equal(plan.suite, 'ML-DSA-65');
  assert.equal(plan.chainId, '274630', 'Unsupported local rehearsal chain');
  hash(plan.migrationId); uint(plan.deadline);
  fields(plan.snapshot, 'number hash timestamp', 'snapshot');
  uint(plan.snapshot.number); hash(plan.snapshot.hash); uint(plan.snapshot.timestamp);
  assert(uint(plan.deadline) > uint(plan.snapshot.timestamp), 'Expired plan');
  for (const identity of [plan.board, plan.token]) {
    fields(identity, 'address codeHash', 'shared contract'); address(identity.address); hash(identity.codeHash);
  }
  account(plan.oldAccount); account(plan.newAccount);
  assert.notEqual(plan.oldAccount.address, plan.newAccount.address, 'Accounts must differ');
  assert.notEqual(plan.oldAccount.keyHash, plan.newAccount.keyHash, 'Root keys must differ');
  assert.equal(plan.newAccount.ownerNonce, '0', 'Destination must be unused');
  for (const identity of [plan.oldAccount, plan.newAccount]) assert(uint(identity.creationBlock) <= uint(plan.snapshot.number), 'Account created after snapshot');
  assert(Array.isArray(plan.grants) && plan.grants.length > 0 && plan.grants.length <= 64, 'Invalid grant inventory');
  plan.grants.forEach(grant);
  assert.deepEqual(plan.grants.map(g => g.id), [...new Set(plan.grants.map(g => g.id))].sort(), 'Grants must be unique and sorted');
  assert(Array.isArray(plan.tasks) && plan.tasks.length > 0 && plan.tasks.length <= 64, 'Invalid task inventory');
  let refund = 0n;
  const taskIds = new Set();
  for (const task of plan.tasks) {
    fields(task, 'id poster bounty deadline status briefHash delegationId', 'task');
    uint(task.id); uint(task.bounty); uint(task.deadline); hash(task.briefHash); hash(task.delegationId);
    assert(!taskIds.has(task.id), 'Duplicate task'); taskIds.add(task.id);
    assert.equal(task.poster, plan.oldAccount.address, 'Escrow belongs to a different poster');
    assert.equal(task.status, '1', 'Only open unfilled tasks are rehearsed');
    assert(plan.grants.some(g => g.id === task.delegationId), 'Unknown task delegation');
    assert(uint(task.deadline) < uint(plan.deadline), 'Refund deadline exceeds migration expiry');
    refund += uint(task.bounty);
  }
  fields(plan.balances, 'old new escrow', 'balances');
  Object.values(plan.balances).forEach(uint);
  assert.equal(plan.balances.new, '0', 'Destination must be unfunded');
  assert.equal(uint(plan.balances.escrow), refund, 'Escrow inventory does not balance');
  fields(plan.transfer, 'to amount nonce refundAmount refundNonce', 'transfer');
  assert.equal(plan.transfer.to, plan.newAccount.address, 'Destination substitution');
  assert.equal(plan.transfer.amount, plan.balances.old, 'Available balance mismatch');
  assert.equal(uint(plan.transfer.refundAmount), refund, 'Refund amount mismatch');
  assert(uint(plan.transfer.amount) > 0n && refund > 0n, 'Both migration transfers must be positive');
  const active = BigInt(plan.grants.filter(g => !g.revoked).length);
  assert.equal(uint(plan.transfer.nonce), uint(plan.oldAccount.ownerNonce) + active, 'Withdrawal nonce differs from revocation sequence');
  assert.equal(uint(plan.transfer.refundNonce), uint(plan.transfer.nonce) + 1n, 'Refund nonce mismatch');
  assert(uint(plan.transfer.refundNonce) < (1n << 256n) - 1n, 'Insufficient owner nonce room');
  fields(plan.newGrant, 'id keyHash perPostCap totalCap validAfter validUntil nonce expiry', 'new grant');
  for (const key of ['keyHash', 'id']) hash(plan.newGrant[key]);
  for (const key of ['perPostCap', 'totalCap', 'validAfter', 'validUntil', 'nonce', 'expiry']) uint(plan.newGrant[key]);
  assert.equal(plan.newGrant.nonce, plan.newAccount.ownerNonce);
  assert(uint(plan.newGrant.perPostCap) > 0n && uint(plan.newGrant.totalCap) >= uint(plan.newGrant.perPostCap), 'Invalid new caps');
  assert(uint(plan.newGrant.totalCap) < 1n << 128n && uint(plan.newGrant.validUntil) < 1n << 64n
    && uint(plan.newGrant.expiry) < 1n << 64n && uint(plan.deadline) < 1n << 64n, 'Contract field overflow');
  assert(uint(plan.newGrant.validAfter) <= uint(plan.snapshot.timestamp)
    && uint(plan.newGrant.validUntil) >= uint(plan.deadline)
    && uint(plan.newGrant.expiry) >= uint(plan.deadline), 'New grant does not cover migration validity');
  const context = { chainId: plan.chainId, account: plan.newAccount.address, board: plan.board.address, token: plan.token.address };
  assert.equal(authorizeDigest(context, plan.newGrant, plan.newGrant.nonce, plan.newGrant.expiry), plan.newGrant.id, 'New grant digest mismatch');
  fields(plan.worker, 'publicKeyHash chainId account board delegationId taskId requestHash', 'worker context');
  hash(plan.worker.publicKeyHash); hash(plan.worker.requestHash); uint(plan.worker.taskId);
  assert.equal(plan.worker.chainId, plan.chainId); assert.equal(plan.worker.account, plan.newAccount.address);
  assert.equal(plan.worker.board, plan.board.address); assert.equal(plan.worker.delegationId, plan.newGrant.id);
  const encoded = canonical(plan);
  assert(Buffer.byteLength(encoded) <= 128 * 1024, 'Migration plan too large');
  return keccak256(toUtf8Bytes(encoded));
}

export function roleDigest(plan, role) {
  assert(['old-root-release', 'new-root-accept'].includes(role), 'Unknown migration role');
  return keccak256(coder.encode(['bytes32', 'bytes32', 'bytes32'], [domain, id(role), migrationDigest(plan)]));
}

export function signMigration(plan, oldRoot, newRoot) {
  assert.equal(oldRoot.publicKey, plan.oldAccount.publicKey, 'Old root differs from plan');
  assert.equal(newRoot.publicKey, plan.newAccount.publicKey, 'New root differs from plan');
  return {
    plan: structuredClone(plan), digest: migrationDigest(plan),
    oldSignature: oldRoot.sign(roleDigest(plan, 'old-root-release')),
    newSignature: newRoot.sign(roleDigest(plan, 'new-root-accept')),
  };
}

// Expected state must be reconstructed independently, including the complete event inventory.
export function verifyMigration(certificate, expected, now) {
  fields(certificate, 'plan digest oldSignature newSignature', 'certificate');
  const digest = migrationDigest(certificate.plan);
  assert.equal(digest, migrationDigest(expected), 'Migration differs from independently observed state');
  assert.equal(certificate.digest, digest, 'Certificate digest mismatch');
  assert(uint(String(now)) >= uint(expected.snapshot.timestamp) && uint(String(now)) <= uint(expected.deadline), 'Certificate outside validity window');
  assert(verifySignature(expected.oldAccount.publicKey, roleDigest(expected, 'old-root-release'), certificate.oldSignature), 'Old root did not authorize migration');
  assert(verifySignature(expected.newAccount.publicKey, roleDigest(expected, 'new-root-accept'), certificate.newSignature), 'New root possession was not proved');
  return digest;
}
