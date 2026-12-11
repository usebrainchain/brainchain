import assert from "node:assert/strict";
import test from "node:test";
import { id, keccak256 } from "ethers";
import { createSigner, EXPANDED_KEY_BYTES, verifySignature } from "../sdk/signer.mjs";
import { signReceipt, verifyReceipt } from "../sdk/receipts.mjs";

const worker = createSigner(new Uint8Array(32).fill(7));
const other = createSigner(new Uint8Array(32).fill(8));
const input = {
  chainId: "274630",
  account: "0x0000000000000000000000000000000000000001",
  board: "0x0000000000000000000000000000000000000002",
  taskId: "1",
  delegationId: id("delegation"),
  requestHash: id("request"),
  resultHash: id("result"),
  resultURI: "ipfs://test-result",
  issuedAt: "1796500000",
};
const expected = { ...input, signerKeyHash: keccak256(worker.publicKey) };

test("ML-DSA-65 signs the framed digest and rejects a different message or key", () => {
  assert.equal((worker.expandedKey.length - 2) / 2, EXPANDED_KEY_BYTES);
  const signature = worker.sign(id("message"));
  assert(verifySignature(worker.publicKey, id("message"), signature));
  assert(!verifySignature(worker.publicKey, id("other message"), signature));
  assert(!verifySignature(other.publicKey, id("message"), signature));
  assert(!verifySignature(worker.publicKey, id("message"), "0x"));
});

test("receipts require the expected task context and independently trusted worker", () => {
  assert(verifyReceipt(signReceipt(worker, input), expected));
  assert(!verifyReceipt(signReceipt(other, input), expected));
  assert.throws(() => verifyReceipt(signReceipt(worker, input), {}), /trusted signer/);
  assert(!verifyReceipt(signReceipt(worker, input), { ...expected, resultURI: "ipfs://other" }));
  assert(!verifyReceipt(signReceipt(worker, input), { ...expected, issuedAt: "1796500001" }));
  assert.throws(() => verifyReceipt(signReceipt(worker, input), { ...expected, accepted: true }), /Unexpected/);
});

test("receipt tampering and cross-task, account, chain or artifact replay fail", () => {
  const envelope = signReceipt(worker, input);
  for (const [field, value] of Object.entries({
    chainId: "1", account: input.board, board: input.account, taskId: "2", delegationId: id("other"),
    requestHash: id("other"), resultHash: id("other"), resultURI: "ipfs://other", issuedAt: "1796500001",
  })) {
    assert(!verifyReceipt({ ...envelope, receipt: { ...envelope.receipt, [field]: value } }, expected), field);
  }
  assert(!verifyReceipt({ ...envelope, receipt: { ...envelope.receipt, accepted: true } }, expected));
  assert(!verifyReceipt({ ...envelope, signature: "0x" }, expected));
});

test("receipt wire integers reject ambiguous encodings", () => {
  for (const taskId of [1, "01", "-1", "1.0", (1n << 256n).toString()]) {
    assert.throws(() => signReceipt(worker, { ...input, taskId }), /Invalid taskId/);
  }
});
