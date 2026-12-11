import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { randomBytes } from "node:crypto";
import { copyFile, mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { id } from "ethers";
import { CONTEXT_VERSION, REQUEST_VERSION } from "../sdk/requests.mjs";

async function cli(script, args, password) {
  const child = spawn(process.execPath, [`scripts/${script}.mjs`, ...args, ...(password ? ["--password-fd", "3"] : [])], { cwd: new URL("../", import.meta.url), stdio: ["ignore", "pipe", "pipe", "pipe"] });
  let stdout = "", stderr = "";
  child.stdout.on("data", (part) => { stdout += part; });
  child.stderr.on("data", (part) => { stderr += part; });
  child.stdio[3].end(password);
  const status = await new Promise((resolve, reject) => { child.on("error", reject); child.on("exit", resolve); });
  return { status, stdout, stderr };
}

test("a restored encrypted key signs reviewed actions and receipts in separate processes", async () => {
  const directory = await mkdtemp(join(tmpdir(), "pq-operator-"));
  const password = randomBytes(32);
  try {
    const original = join(directory, "original", "root.json");
    const restored = join(directory, "backup", "root.json");
    const created = await cli("key", ["create", original], password);
    assert.equal(created.status, 0, created.stderr);
    const identity = JSON.parse(created.stdout);
    assert.equal(identity.authenticated, true);
    await mkdir(join(directory, "backup"), { mode: 0o700 });
    await copyFile(original, restored);
    await rm(original);
    const check = await cli("key", ["check", restored], password);
    assert.equal(check.status, 0, check.stderr);
    assert.deepEqual(JSON.parse(check.stdout), identity);
    const locked = await cli("key", ["inspect", restored]);
    assert.equal(JSON.parse(locked.stdout).authenticated, false);

    const domain = { chainId: "274630", account: "0x1111111111111111111111111111111111111111", board: "0x2222222222222222222222222222222222222222", token: "0x3333333333333333333333333333333333333333" };
    const context = { version: CONTEXT_VERSION, suite: "ML-DSA-65", ...domain, ownerKeyHash: identity.keyHash };
    const request = { version: REQUEST_VERSION, suite: "ML-DSA-65", context: domain, action: "withdraw", parameters: { to: "0x4444444444444444444444444444444444444444", amount: "800", nonce: "2", expiry: String(Math.floor(Date.now() / 1000) + 3600) } };
    const requestFile = join(directory, "request.json"), contextFile = join(directory, "context.json"), envelopeFile = join(directory, "signed.json");
    await writeFile(requestFile, JSON.stringify(request));
    await writeFile(contextFile, JSON.stringify(context));
    const reviewed = await cli("intent", ["review", requestFile, contextFile]);
    assert.equal(reviewed.status, 0, reviewed.stderr);
    const reviewedDigest = JSON.parse(reviewed.stdout).digest;
    const missingReview = await cli("intent", ["sign", restored, requestFile, contextFile, envelopeFile], password);
    assert.notEqual(missingReview.status, 0);
    assert.match(missingReview.stderr, /reviewed-digest/);
    await writeFile(requestFile, JSON.stringify({ ...request, parameters: { ...request.parameters, to: domain.board } }));
    const changedAfterReview = await cli("intent", ["sign", restored, requestFile, contextFile, envelopeFile, "--reviewed-digest", reviewedDigest], password);
    assert.notEqual(changedAfterReview.status, 0);
    assert.match(changedAfterReview.stderr, /changed requests/);
    await writeFile(requestFile, JSON.stringify(request));
    const signed = await cli("intent", ["sign", restored, requestFile, contextFile, envelopeFile, "--reviewed-digest", reviewedDigest], password);
    assert.equal(signed.status, 0, signed.stderr);
    assert.equal(JSON.parse(signed.stdout).broadcast, false);
    const verified = await cli("intent", ["verify", envelopeFile, contextFile]);
    assert.equal(verified.status, 0, verified.stderr);
    assert.equal(JSON.parse(verified.stdout).digest, JSON.parse(reviewed.stdout).digest);
    const before = await readFile(envelopeFile, "utf8");
    const duplicate = await cli("intent", ["sign", restored, requestFile, contextFile, envelopeFile, "--reviewed-digest", reviewedDigest], password);
    assert.notEqual(duplicate.status, 0);
    assert.equal(await readFile(envelopeFile, "utf8"), before);

    const receiptInput = { chainId: domain.chainId, account: domain.account, board: domain.board, taskId: "1", delegationId: id("grant"), requestHash: id("request"), resultHash: id("result"), resultURI: "urn:brainchain:test:result", issuedAt: String(Math.floor(Date.now() / 1000)) };
    const receiptFile = join(directory, "receipt-input.json"), receiptOutput = join(directory, "receipt.json"), expectedFile = join(directory, "receipt-context.json");
    await writeFile(receiptFile, JSON.stringify(receiptInput));
    const { resultURI, issuedAt, ...expected } = receiptInput;
    await writeFile(expectedFile, JSON.stringify({ ...expected, signerKeyHash: identity.publicKeyHash }));
    const receipt = await cli("sign-receipt", ["sign", restored, receiptFile, receiptOutput], password);
    assert.equal(receipt.status, 0, receipt.stderr);
    const verifiedReceipt = await cli("verify-receipt", [receiptOutput, expectedFile]);
    assert.equal(verifiedReceipt.status, 0, verifiedReceipt.stderr);
    const wrongPassword = await cli("key", ["check", restored], Buffer.from("wrong password"));
    assert.notEqual(wrongPassword.status, 0);
    assert.equal(wrongPassword.stdout, "");
    for (const output of [created, check, signed, receipt, wrongPassword]) {
      assert.equal((output.stdout + output.stderr).includes(password.toString("hex")), false);
    }
  } finally {
    password.fill(0);
    await rm(directory, { recursive: true, force: true });
  }
});
