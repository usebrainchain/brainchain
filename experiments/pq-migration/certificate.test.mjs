import assert from 'node:assert/strict';
import { after, test } from 'node:test';
import { createRequire } from 'node:module';
import { createSigner } from '../pq-agent/sdk/signer.mjs';
import { authorizeDigest } from '../pq-agent/sdk/intents.mjs';
import { VERSION, migrationDigest, roleDigest, signMigration, verifyMigration } from './certificate.mjs';
const requireAgent = createRequire(new URL('../pq-agent/package.json', import.meta.url));
const { getAddress, id } = requireAgent('ethers');
const oldRoot = createSigner(), newRoot = createSigner();
after(() => { oldRoot.destroy(); newRoot.destroy(); });
const addr = n => getAddress('0x' + n.toString(16).padStart(40, '0'));
function plan() {
  const account = (root, n, nonce) => ({ address: addr(n), publicKey: root.publicKey, publicKeyHash: root.publicKeyHash, keyHash: root.keyHash, codeHash: id(`account${n}`), verifier: addr(3), verifierCodeHash: id('verifier'), helper: addr(4), helperCodeHash: id('helper'), creationBlock: '1', ownerNonce: nonce });
  const context = { chainId: '274630', account: addr(2), board: addr(5), token: addr(6) };
  const newGrant = { keyHash: id('session'), perPostCap: '10', totalCap: '20', validAfter: '100', validUntil: '500', nonce: '0', expiry: '500' };
  newGrant.id = authorizeDigest(context, newGrant, '0', '500');
  return {
    version: VERSION, suite: 'ML-DSA-65', chainId: '274630', migrationId: id('migration'), deadline: '500', snapshot: { number: '2', hash: id('block'), timestamp: '100' },
    board: { address: addr(5), codeHash: id('board') }, token: { address: addr(6), codeHash: id('token') }, oldAccount: account(oldRoot, 1, '1'), newAccount: account(newRoot, 2, '0'),
    grants: [{ id: id('grant'), keyHash: id('old session'), perPostCap: '20', totalCap: '40', spent: '20', validAfter: '50', validUntil: '500', nonce: '1', revoked: false }],
    tasks: [{ id: '1', poster: addr(1), bounty: '20', deadline: '300', status: '1', briefHash: id('brief'), delegationId: id('grant') }], balances: { old: '80', new: '0', escrow: '20' },
    transfer: { to: addr(2), amount: '80', nonce: '2', refundAmount: '20', refundNonce: '3' }, newGrant,
    worker: { publicKeyHash: id('worker'), chainId: '274630', account: addr(2), board: addr(5), delegationId: newGrant.id, taskId: '2', requestHash: id('next brief') },
  };
}
test('both roots authorize a role-separated offchain certificate', () => {
  const expected = plan(); const cert = signMigration(expected, oldRoot, newRoot);
  assert.equal(verifyMigration(cert, expected, '100'), migrationDigest(expected));
  assert.notEqual(roleDigest(expected, 'old-root-release'), roleDigest(expected, 'new-root-accept'));
  assert.throws(() => verifyMigration({ ...cert, newSignature: cert.oldSignature }, expected, '100'), /possession/);
  assert.throws(() => verifyMigration(cert, expected, '501'), /validity/);
  assert.throws(() => verifyMigration(cert, expected, '99'), /validity/);
});
test('trusted context rejects internally consistent substitutions and stale snapshots', () => {
  const expected = plan(); const cert = signMigration(expected, oldRoot, newRoot);
  const cases = [
    p => { p.newAccount.address = addr(8); p.transfer.to = addr(8); p.worker.account = addr(8); p.newGrant.id = authorizeDigest({ chainId: p.chainId, account: addr(8), board: p.board.address, token: p.token.address }, p.newGrant, '0', '500'); p.worker.delegationId = p.newGrant.id; },
    p => { p.oldAccount.codeHash = id('different code'); },
    p => { p.worker.publicKeyHash = id('different worker'); },
    p => { p.snapshot.hash = id('different block'); },
    p => { p.grants[0].spent = '21'; p.grants[0].nonce = '2'; },
  ];
  for (const change of cases) {
    const changed = structuredClone(expected); change(changed);
    assert.throws(() => verifyMigration({ ...cert, plan: changed }, expected, '100'));
  }
  const advanced = structuredClone(expected); advanced.oldAccount.ownerNonce = '2'; advanced.transfer.nonce = '3'; advanced.transfer.refundNonce = '4';
  assert.throws(() => verifyMigration(cert, advanced, '100'), /independently observed/);
});
test('schema, inventory, root binding, escrow identity and nonce room fail closed', () => {
  for (const change of [
    p => { p.chainId = '1'; }, p => { p.transfer.to = addr(8); },
    p => { p.newAccount.publicKey = oldRoot.publicKey; }, p => { p.grants = []; },
    p => { p.tasks[0].poster = p.newAccount.address; }, p => { p.tasks[0].status = '2'; },
    p => { p.extra = 'ignored'; }, p => { p.newGrant.validUntil = '0'; },
    p => { p.balances.old = '0'; p.transfer.amount = '0'; },
    p => { p.newGrant.validUntil = '99'; p.newGrant.validAfter = '50'; },
    p => { p.newGrant.expiry = '499'; },
    p => { p.newGrant.validAfter = '101'; },
    p => { p.oldAccount.ownerNonce = ((1n << 256n) - 3n).toString(); p.transfer.nonce = ((1n << 256n) - 2n).toString(); p.transfer.refundNonce = ((1n << 256n) - 1n).toString(); },
  ]) { const changed = plan(); change(changed); assert.throws(() => migrationDigest(changed)); }
});

test('event inventory reconciles every root mutation and every session spend', async () => {
  const { reconcileHistory } = await import('./inventory.mjs');
  const p = plan(); const g = p.grants[0]; const t = p.tasks[0];
  const events = [
    { name: 'Authorized', id: g.id, keyHash: g.keyHash, perPostCap: g.perPostCap, totalCap: g.totalCap, validAfter: g.validAfter, validUntil: g.validUntil },
    { name: 'Posted', id: g.id, taskId: t.id, bounty: t.bounty },
  ];
  assert.deepEqual(reconcileHistory(events, '1', p.grants, p.tasks), { authorized: 1, revoked: 0, withdrawn: 0, posted: 1 });
  assert.throws(() => reconcileHistory(events.slice(1), '1', [], p.tasks), /Root event inventory/);
  assert.throws(() => reconcileHistory(events.slice(0, 1), '1', p.grants, []), /Session nonce/);
  assert.throws(() => reconcileHistory(events, '1', [], p.tasks), /Incomplete grant/);
  assert.throws(() => reconcileHistory(events, '1', [{ ...g, spent: '21' }], p.tasks), /spending/);
  assert.throws(() => reconcileHistory(events, '1', [{ ...g, revoked: true }], p.tasks), /Revocation/);
});
