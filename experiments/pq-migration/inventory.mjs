import assert from 'node:assert/strict';

// Completeness is relative to an honest RPC's canonical history from the trusted creation block.
export function reconcileHistory(events, ownerNonce, grants, tasks) {
  const roots = events.filter(event => ['Authorized', 'Revoked', 'Withdrawn'].includes(event.name));
  assert.equal(BigInt(roots.length), BigInt(ownerNonce), 'Root event inventory differs from owner nonce');
  const authorized = events.filter(event => event.name === 'Authorized');
  const revoked = events.filter(event => event.name === 'Revoked');
  const posted = events.filter(event => event.name === 'Posted');
  assert.equal(new Set(authorized.map(event => event.id)).size, authorized.length, 'Duplicate authorization history');
  assert.equal(new Set(revoked.map(event => event.id)).size, revoked.length, 'Duplicate revocation history');
  assert.equal(new Set(posted.map(event => event.taskId)).size, posted.length, 'Duplicate task history');
  assert.deepEqual(grants.map(grant => grant.id).sort(), authorized.map(event => event.id).sort(), 'Incomplete grant inventory');
  for (const grant of grants) {
    const origin = authorized.find(event => event.id === grant.id);
    for (const field of ['keyHash', 'perPostCap', 'totalCap', 'validAfter', 'validUntil']) assert.equal(grant[field], origin[field], `Grant ${field} differs from authorization history`);
    const posts = posted.filter(event => event.id === grant.id);
    assert.equal(BigInt(grant.nonce), BigInt(posts.length), 'Session nonce differs from post inventory');
    assert.equal(BigInt(grant.spent), posts.reduce((sum, event) => sum + BigInt(event.bounty), 0n), 'Grant spending differs from post inventory');
    assert.equal(grant.revoked, revoked.some(event => event.id === grant.id), 'Revocation history differs from state');
  }
  assert(revoked.every(event => grants.some(grant => grant.id === event.id)), 'Revocation without authorization');
  assert.deepEqual(tasks.map(task => task.id).sort(), posted.map(event => event.taskId).sort(), 'Incomplete task inventory');
  for (const task of tasks) {
    const post = posted.find(event => event.taskId === task.id);
    assert.equal(task.delegationId, post.id, 'Task delegation changed');
    assert.equal(task.bounty, post.bounty, 'Task bounty changed');
  }
  return { authorized: authorized.length, revoked: revoked.length, withdrawn: roots.length - authorized.length - revoked.length, posted: posted.length };
}
