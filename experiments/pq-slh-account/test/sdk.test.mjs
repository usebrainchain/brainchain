import assert from "node:assert/strict";
import test from "node:test";
import { slh_dsa_sha2_192s as slh } from "@noble/post-quantum/slh-dsa.js";
import { getBytes, id, keccak256, toUtf8Bytes } from "ethers";
import {
  CONTEXT_HASH, INTENT_FIELDS, INTENT_TYPE, INTENT_TYPEHASH, SELECTORS, SUITE_ID, ZERO_HASH, authorizeIntent, canonicalIntent,
  encodeIntent, intentDigest, postIntent, revokeAllIntent, revokeIntent, withdrawIntent,
} from "../sdk/intents.mjs";
import { receiptDigest, signReceipt, verifyReceipt } from "../sdk/receipts.mjs";
import { MAX_CHAIN_STEPS, MAX_SIGNING_ATTEMPTS, chainSteps, createSigner, KEY_BYTES, SIGNATURE_BYTES, SIGNATURE_CONTEXT, SUITE, verifySignature } from "../sdk/signer.mjs";
import { createHash } from "node:crypto";

const context = {
  chainId: "31337",
  account: "0x00000000000000000000000000000000000000a1",
  board: "0x00000000000000000000000000000000000000b2",
  token: "0x00000000000000000000000000000000000000c3",
  ownerKeyHash: id("root key"),
};
const header = { epoch: "2", nonce: "7", expiry: "160" };
const grant = { suite: SUITE_ID, keyHash: id("session key"), perPostCap: "5", totalCap: "10", validAfter: "100", validUntil: "200" };
const task = { bounty: "5", deadline: "180", briefHash: "0x" + "44".repeat(32), briefURI: "ipfs://request" };
const known = () => postIntent({ ...context, ownerKeyHash: "0x" + "11".repeat(32) }, "0x" + "22".repeat(32), "0x" + "33".repeat(32), task, "6", header);

const pad = (hex, left = true) => left ? hex.slice(2).padStart(64, "0") : hex.slice(2).padEnd(64, "0");
const decimal = value => BigInt(value).toString(16).padStart(64, "0");

test("suite, context and intent type are fixed identifiers", () => {
  assert.equal(SUITE, "SLH-DSA-SHA2-192s");
  assert.equal(SUITE_ID, keccak256(toUtf8Bytes("SLH-DSA-SHA2-192s")));
  assert.equal(CONTEXT_HASH, keccak256(toUtf8Bytes(SIGNATURE_CONTEXT)));
  assert.equal(INTENT_TYPEHASH, keccak256(toUtf8Bytes(INTENT_TYPE)));
  assert.deepEqual(INTENT_FIELDS, ["suite", "context", "chainId", "account", "epoch", "grant", "keyHash", "nonce", "expiry", "target", "selector", "argsHash", "spendCap"]);
  assert.deepEqual(SELECTORS, { authorize: "0x2b8559a1", revoke: "0xdd262793", revokeAll: "0xc528b3c2", withdraw: "0xa9059cbb", postTask: "0xff6a51ce" });
});

test("the canonical encoding is exactly fourteen ABI words, checked against a manual encoding", () => {
  const intent = known();
  const encoded = encodeIntent(intent);
  assert.equal(getBytes(encoded).length, 448);
  const manual = "0x" + [
    pad(INTENT_TYPEHASH), pad(intent.suite), pad(intent.context), decimal(intent.chainId), pad(intent.account), decimal(intent.epoch), pad(intent.grant),
    pad(intent.keyHash), decimal(intent.nonce), decimal(intent.expiry), pad(intent.target), pad(intent.selector, false), pad(intent.argsHash), decimal(intent.spendCap),
  ].join("");
  assert.equal(encoded, manual);
  assert.equal(intentDigest(intent), keccak256(manual));
  assert.equal(intentDigest(intent), "0xceeedd673ceb2b4fea48777b8d04b0eb4fd3505c4c116e9a2823e19e5069649a");
});

test("every intent field changes the digest", () => {
  const intent = known();
  const changes = {
    chainId: "274630", account: context.board, epoch: "3", grant: id("other grant"), keyHash: id("other key"), nonce: "8",
    expiry: "161", target: context.token, selector: SELECTORS.withdraw, argsHash: id("other args"), spendCap: "7",
  };
  const digests = new Set([intentDigest(intent)]);
  for (const [field, value] of Object.entries(changes)) digests.add(intentDigest({ ...intent, [field]: value }));
  assert.equal(digests.size, Object.keys(changes).length + 1);
});

test("unknown suites, contexts, fields and non-canonical values are refused", () => {
  const intent = known();
  assert.throws(() => intentDigest({ ...intent, suite: id("SLH-DSA-SHAKE-192s") }), /Unsupported suite/);
  assert.throws(() => intentDigest({ ...intent, suite: id("ML-DSA-65") }), /Unsupported suite/);
  assert.throws(() => intentDigest({ ...intent, context: id("other context") }), /signature context/);
  assert.throws(() => intentDigest({ ...intent, extra: "1" }), /Unexpected intent fields/);
  const missing = { ...intent };
  delete missing.spendCap;
  assert.throws(() => intentDigest(missing), /Unexpected intent fields/);
  assert.throws(() => intentDigest({ ...intent, nonce: "07" }), /nonce/);
  assert.throws(() => intentDigest({ ...intent, epoch: (1n << 64n).toString() }), /epoch/);
  assert.throws(() => intentDigest({ ...intent, expiry: -1 }), /expiry/);
  assert.throws(() => intentDigest({ ...intent, selector: "0x1234" }), /selector/);
  assert.throws(() => intentDigest({ ...intent, grant: "0x1234" }), /grant/);
  assert.throws(() => intentDigest({ ...intent, account: "0x1234" }), /account/);
  assert.equal(canonicalIntent(intent).account, "0x00000000000000000000000000000000000000A1");
});

test("action builders bind the call the account will execute", () => {
  const root = [authorizeIntent(context, grant, header), revokeIntent(context, id("grant"), header), revokeAllIntent(context, header), withdrawIntent(context, context.board, "2", header)];
  for (const intent of root) {
    assert.equal(intent.grant, ZERO_HASH);
    assert.equal(intent.keyHash, context.ownerKeyHash);
  }
  assert.deepEqual(root.map(i => [i.target, i.selector, String(i.spendCap)]), [
    [context.account, SELECTORS.authorize, "0"], [context.account, SELECTORS.revoke, "0"], [context.account, SELECTORS.revokeAll, "0"], [context.token, SELECTORS.withdraw, "2"],
  ]);
  assert.equal(new Set(root.map(intentDigest)).size, root.length);
  for (const [field, value] of Object.entries({ suite: id("x"), keyHash: id("another key"), perPostCap: "4", totalCap: "11", validAfter: "101", validUntil: "201" })) {
    assert.notEqual(authorizeIntent(context, { ...grant, [field]: value }, header).argsHash, root[0].argsHash, field);
  }
  assert.notEqual(withdrawIntent(context, context.account, "2", header).argsHash, root[3].argsHash);
  assert.notEqual(withdrawIntent(context, context.board, "3", header).argsHash, root[3].argsHash);
  const session = postIntent(context, id("grant"), grant.keyHash, task, "5", header);
  assert.deepEqual([session.target, session.selector, session.grant, session.keyHash], [context.board, SELECTORS.postTask, id("grant"), grant.keyHash]);
  for (const [field, value] of Object.entries({ bounty: "4", deadline: "181", briefHash: id("other request"), briefURI: "ipfs://other" })) {
    assert.notEqual(postIntent(context, id("grant"), grant.keyHash, { ...task, [field]: value }, "5", header).argsHash, session.argsHash, field);
  }
  assert.throws(() => postIntent(context, id("grant"), grant.keyHash, { ...task, briefURI: 7 }, "5", header), /briefURI/);
  assert.throws(() => postIntent(context, id("grant"), grant.keyHash, { ...task, bounty: (1n << 128n).toString() }, "5", header), /bounty/);
});

test("SLH signatures and receipts preserve suite, trusted context and signer lifetime", async t => {
  const signer = createSigner();
  try {
    const input = {
      chainId: context.chainId, account: context.account, board: context.board, taskId: "1",
      delegationId: id("grant"), authorizationEpoch: "0", requestHash: task.briefHash,
      resultHash: id("result"), resultURI: "ipfs://result", issuedAt: "150",
    };
    const expected = { ...input, signerKeyHash: signer.keyHash };
    const envelope = signReceipt(signer, input);
    const digest = receiptDigest(envelope.receipt);

    await t.test("the exact 32-byte payload and FIPS 205 context are required", () => {
      assert.equal(signer.suite, SUITE);
      assert.equal(signer.signatureContext, SIGNATURE_CONTEXT);
      assert.equal(getBytes(signer.publicKey).length, KEY_BYTES);
      assert.equal(getBytes(envelope.signature).length, SIGNATURE_BYTES);
      assert.equal(signer.keyHash, keccak256(signer.publicKey));
      assert(verifySignature(signer.publicKey, digest, envelope.signature));
      assert(!verifySignature(signer.publicKey, id("other payload"), envelope.signature));
      assert(!slh.verify(getBytes(envelope.signature), getBytes(digest), getBytes(signer.publicKey), {
        context: toUtf8Bytes("brainchain.slh-dsa-sha2-192s.other.v1"),
      }));
      assert.throws(() => signer.sign("0x01"), /32-byte digest/);
      assert.throws(() => signReceipt({ ...signer, suite: "ML-DSA-65" }, input), /Unsupported receipt signer/);
    });

    await t.test("trusted own context and independently selected signer identity are required", () => {
      assert(verifyReceipt(envelope, expected));
      assert(!verifyReceipt(envelope, { ...expected, signerKeyHash: id("other worker") }));
      assert(!verifyReceipt(envelope, { ...expected, authorizationEpoch: "1" }));
      assert.throws(() => verifyReceipt(envelope, Object.create(expected)), /trusted signerKeyHash/);
      const inheritedEpoch = { ...expected };
      delete inheritedEpoch.authorizationEpoch;
      Object.setPrototypeOf(inheritedEpoch, { authorizationEpoch: "0" });
      assert.throws(() => verifyReceipt(envelope, inheritedEpoch), /trusted signerKeyHash/);
      assert.throws(() => verifyReceipt(envelope, { ...expected, authorizationEpoch: undefined }), /trusted signerKeyHash/);
      assert.throws(() => verifyReceipt(envelope, Object.assign([], expected)), /trusted signerKeyHash/);
      assert.throws(() => verifyReceipt(envelope, { ...expected, accepted: true }), /Unexpected receipt expectation/);
      const hiddenSigner = { ...expected };
      Object.defineProperty(hiddenSigner, "signerKeyHash", { value: id("other worker"), enumerable: false });
      assert(!verifyReceipt(envelope, hiddenSigner));
    });

    await t.test("receipt fields cannot change without invalidating the signature", () => {
      for (const [field, value] of Object.entries({
        version: "brainchain.work-receipt.v1", suite: "ML-DSA-65", signatureContext: "other",
        chainId: "1", account: context.board, board: context.account, taskId: "2", delegationId: id("other"),
        authorizationEpoch: "1", requestHash: id("other"), resultHash: id("other"),
        resultURI: "ipfs://other", signerKeyHash: id("other worker"), issuedAt: "151",
      })) {
        assert(!verifyReceipt({ ...envelope, receipt: { ...envelope.receipt, [field]: value } }, expected), field);
      }
    });

    await t.test("destroyed signers cannot sign again; existing signatures remain verifiable", () => {
      signer.destroy();
      assert.throws(() => signer.sign(digest), /destroyed/);
      assert(verifyReceipt(envelope, expected));
    });
  } finally {
    signer.destroy();
  }
});

const seedOf = label => new Uint8Array(createHash("shake256", { outputLength: 72 }).update(label).digest());
const entropyOf = label => new Uint8Array(createHash("shake256", { outputLength: 24 }).update(label).digest());
function sequence(values) {
  let calls = 0;
  return { next: () => Uint8Array.from(values[calls++ % values.length]), calls: () => calls };
}

test("the signer re-signs above the step cap, within a bounded number of attempts", async t => {
  const digest = id("capped signing digest");
  const seed = seedOf("brainchain.pq-slh-account.test.capped-signer");
  const entropies = [0, 1, 2, 3].map(i => entropyOf(`brainchain.pq-slh-account.test.entropy.${i}`));
  const walks = entropies.map(e => {
    const signer = createSigner(seed, { entropy: () => Uint8Array.from(e) });
    try { return signer.signReport(digest); } finally { signer.destroy(); }
  });

  await t.test("defaults are the verifier's cap and four attempts", () => {
    assert.equal(MAX_CHAIN_STEPS, 3300);
    assert.equal(MAX_SIGNING_ATTEMPTS, 4);
    for (const walk of walks) {
      assert.equal(walk.attempts, 1);
      assert(walk.chainSteps <= MAX_CHAIN_STEPS);
      assert.deepEqual(chainSteps(createSigner(seed).publicKey, digest, walk.signature), { steps: walk.chainSteps, valid: true });
    }
  });

  await t.test("a signature above the cap is discarded and the digest signed again with fresh randomness", () => {
    const order = [0, 1, 2, 3].sort((a, b) => walks[b].chainSteps - walks[a].chainSteps);
    const [high, low] = [order[0], order[3]];
    assert(walks[high].chainSteps > walks[low].chainSteps, "fixture needs two different walks");
    const entropy = sequence([entropies[high], entropies[low]]);
    const signer = createSigner(seed, { maxChainSteps: walks[low].chainSteps, entropy: entropy.next });
    try {
      const report = signer.signReport(digest);
      assert.equal(report.attempts, 2);
      assert.deepEqual(report.rejectedSteps, [walks[high].chainSteps]);
      assert.equal(report.signature, walks[low].signature);
      assert.equal(entropy.calls(), 2);
      assert(verifySignature(signer.publicKey, digest, report.signature));
    } finally {
      signer.destroy();
    }
  });

  await t.test("after maxAttempts the signer throws instead of looping or switching suite", () => {
    const entropy = sequence(entropies);
    const signer = createSigner(seed, { maxChainSteps: 0, maxAttempts: 3, entropy: entropy.next });
    try {
      assert.throws(() => signer.sign(digest), /No signature within 0 WOTS\+ chain steps after 3 attempts/);
      assert.equal(entropy.calls(), 3);
    } finally {
      signer.destroy();
    }
  });

  await t.test("the cap can only be lowered and the attempts stay bounded", () => {
    assert.throws(() => createSigner(seed, { maxChainSteps: 3301 }), /maxChainSteps/);
    assert.throws(() => createSigner(seed, { maxChainSteps: 3300.5 }), /maxChainSteps/);
    assert.throws(() => createSigner(seed, { maxAttempts: 0 }), /maxAttempts/);
    assert.throws(() => createSigner(seed, { maxAttempts: 17 }), /maxAttempts/);
    assert.throws(() => createSigner(seed, { entropy: "fixed" }), /entropy/);
    const short = createSigner(seed, { entropy: () => new Uint8Array(23) });
    try { assert.throws(() => short.sign(digest), /24 bytes/); } finally { short.destroy(); }
  });

  await t.test("step counts follow the reference transcript and refuse malformed inputs", () => {
    const key = createSigner(seed).publicKey;
    assert.equal(chainSteps(key, digest, "0x00"), null);
    assert.equal(chainSteps("0x00", digest, walks[0].signature), null);
    assert.deepEqual(chainSteps(key, id("other digest"), walks[0].signature).valid, false);
    assert.equal(walks.every(w => w.chainSteps % 15 === 0), true);
  });
});
