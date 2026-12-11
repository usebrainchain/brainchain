import assert from "node:assert/strict";
import test from "node:test";
import { id } from "ethers";
import { createSigner } from "../sdk/signer.mjs";
import { CONTEXT_VERSION, REQUEST_VERSION, prepareIntent, signIntent, verifyIntent } from "../sdk/requests.mjs";

const root = createSigner(new Uint8Array(32).fill(31));
const session = createSigner(new Uint8Array(32).fill(32));
const now = 2000;
const domain = { chainId: "274630", account: "0x1111111111111111111111111111111111111111", board: "0x2222222222222222222222222222222222222222", token: "0x3333333333333333333333333333333333333333" };
const trusted = { version: CONTEXT_VERSION, suite: "ML-DSA-65", ...domain, ownerKeyHash: root.keyHash, delegation: { id: id("grant"), keyHash: session.keyHash } };
const requests = {
  authorize: { grant: { keyHash: session.keyHash, perPostCap: "100", totalCap: "250", validAfter: "1900", validUntil: "4000" }, nonce: "0", expiry: "3000" },
  post: { id: trusted.delegation.id, bounty: "100", deadline: "3500", briefHash: id("request"), briefURI: "urn:brainchain:request", nonce: "0", expiry: "3000" },
  revoke: { id: trusted.delegation.id, nonce: "1", expiry: "3000" },
  withdraw: { to: "0x4444444444444444444444444444444444444444", amount: "800", nonce: "2", expiry: "3000" },
};
const request = (action) => ({ version: REQUEST_VERSION, suite: "ML-DSA-65", context: { ...domain }, action, parameters: structuredClone(requests[action]) });

test("each supported action produces a verifiable zero-value account transaction", () => {
  for (const action of Object.keys(requests)) {
    const signer = action === "post" ? session : root;
    const envelope = signIntent(signer, request(action), trusted, now);
    assert.deepEqual(verifyIntent(envelope, trusted, now), envelope.transaction);
    assert.equal(envelope.transaction.to, domain.account);
    assert.equal(envelope.transaction.value, "0");
    assert.equal(envelope.transaction.chainId, "274630");
    assert.equal(envelope.digest, prepareIntent(request(action), trusted, now).digest);
  }
});

test("signing requires an independent account and delegation identity", () => {
  for (const field of ["account", "board", "token"]) {
    const altered = request("withdraw");
    altered.context[field] = requests.withdraw.to;
    assert.throws(() => signIntent(root, altered, trusted, now), /differs from trusted context/);
  }
  const otherChain = request("withdraw");
  otherChain.context.chainId = "274663";
  assert.throws(() => signIntent(root, otherChain, trusted, now), /Only BrainChain testnet/);
  assert.throws(() => signIntent(session, request("withdraw"), trusted, now), /Signer differs/);
  assert.throws(() => signIntent(root, request("post"), trusted, now), /Signer differs/);
  const { delegation, ...withoutDelegation } = trusted;
  assert.throws(() => signIntent(session, request("post"), withoutDelegation, now), /independently trusted delegation/);
  assert.throws(() => signIntent(session, request("post"), { ...trusted, delegation: { ...delegation, id: id("another grant") } }, now), /independently trusted delegation/);
});

test("extra fields and ambiguous or expired parameters are rejected before signing", () => {
  const bad = [];
  bad.push({ ...request("withdraw"), digest: id("blind digest") });
  bad.push({ ...request("withdraw"), suite: "ECDSA" });
  bad.push({ ...request("withdraw"), version: "brainchain.account-intent.v2" });
  bad.push({ ...request("withdraw"), action: "execute" });
  for (const [field, value] of [["amount", 800], ["amount", "0800"], ["amount", "-1"], ["amount", String(1n << 256n)], ["nonce", "1e3"], ["expiry", "1999"], ["gas", "100"]]) {
    const item = request("withdraw");
    item.parameters[field] = value;
    bad.push(item);
  }
  const grant = request("authorize");
  grant.parameters.grant.totalCap = "99";
  bad.push(grant);
  const emptyGrant = request("authorize");
  emptyGrant.parameters.grant.perPostCap = "0";
  bad.push(emptyGrant);
  const post = request("post");
  post.parameters.briefURI = "a".repeat(4097);
  bad.push(post);
  for (const item of bad) assert.throws(() => signIntent(root, item, trusted, now));
});

test("signed envelopes reject changed intent, calldata, recipient, signature and signer", () => {
  const envelope = signIntent(root, request("withdraw"), trusted, now);
  const mutations = [
    (e) => { e.request.parameters.amount = "801"; },
    (e) => { e.request.parameters.to = domain.board; },
    (e) => { e.transaction.to = domain.board; },
    (e) => { e.transaction.value = "1"; },
    (e) => { e.transaction.data += "00"; },
    (e) => { e.transaction.chainId = "274663"; },
    (e) => { e.publicKey = session.publicKey; },
    (e) => { e.signature = "0x" + "00".repeat(3309); },
    (e) => { e.signature = "0x" + "00".repeat(65); },
    (e) => { e.digest = id("changed"); },
    (e) => { e.extra = true; },
  ];
  for (const mutate of mutations) {
    const changed = structuredClone(envelope);
    mutate(changed);
    assert.throws(() => verifyIntent(changed, trusted, now));
  }
  assert.throws(() => verifyIntent(envelope, trusted, 3001), /expired/);
});
