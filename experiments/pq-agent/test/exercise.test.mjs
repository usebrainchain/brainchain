import assert from "node:assert/strict";
import { chmod, mkdtemp, readFile, readdir, rm, stat, symlink, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { Interface, id } from "ethers";
import { exerciseRequests, exerciseTiming, postedTask, readExerciseRecord, saveExerciseRecord } from "../sdk/exercise.mjs";
import { createSigner } from "../sdk/signer.mjs";
import { CONTEXT_VERSION, prepareIntent, signIntent, verifyIntent } from "../sdk/requests.mjs";

const context = {
  chainId: "274630", account: "0x0000000000000000000000000000000000000001",
  board: "0x0000000000000000000000000000000000000002", token: "0x0000000000000000000000000000000000000003",
};
const accountABI = new Interface(["event Posted(bytes32 indexed id,uint256 indexed taskId,bytes32 indexed digest,uint128 bounty)"]);
const boardABI = new Interface(["event Posted(uint256 indexed id,address indexed poster,uint128 bounty,uint64 deadline,bytes32 briefHash,string briefURI)"]);

function fixture() {
  const owner = createSigner(new Uint8Array(32).fill(61));
  const session = createSigner(new Uint8Array(32).fill(62));
  const trusted = { version: CONTEXT_VERSION, suite: "ML-DSA-65", ...context, ownerKeyHash: owner.keyHash };
  const run = {
    id: id("fixed exercise"), context, trusted, keys: { session: { keyHash: session.keyHash } },
    ...exerciseTiming(1000n, { minDuration: 1800n, maxDuration: 604800n, minBounty: 1000000n }, 1800),
    relayer: "0x0000000000000000000000000000000000000004",
  };
  const requests = exerciseRequests(run);
  const sessionContext = { ...trusted, delegation: { id: requests.delegationId, keyHash: session.keyHash } };
  return { owner, session, run, requests, trusted: sessionContext };
}

test("exercise timing accounts for an idle chain head and leaves a bounded retry window", () => {
  const timing = exerciseTiming(1000n, { minDuration: 1800n, maxDuration: 604800n, minBounty: 1000000n }, 1800);
  assert.deepEqual(timing, { startedAt: "1800", validAfter: "1000", deadline: "9000", expiry: "88200" });
  const ahead = exerciseTiming(2000n, { minDuration: 6000n, maxDuration: 604800n, minBounty: 1000000n }, 1800);
  assert.equal(ahead.startedAt, "2000");
  assert.equal(ahead.deadline, "11600");
  const bounded = exerciseTiming(1000n, { minDuration: 60n, maxDuration: 3600n, minBounty: 1000000n }, 1000);
  assert.equal(bounded.deadline, "4600");
  assert.throws(() => exerciseTiming(1000n, { minDuration: 60n, maxDuration: 100n, minBounty: 1000000n }, 1000), /duration/);
  assert.throws(() => exerciseTiming(1000n, { minDuration: 86400n, maxDuration: 100000n, minBounty: 1000000n }, 1000), /expiry/);
  assert.throws(() => exerciseTiming(1000n, { minDuration: 60n, maxDuration: 3600n, minBounty: 10000001n }, 1000), /bounty/);
});

test("the retained exercise binds caps, nonces, recipients and the exact reusable pre-revocation intent", () => {
  const f = fixture();
  try {
    assert.equal(f.requests.authorize.parameters.grant.perPostCap, "10000000");
    assert.equal(f.requests.authorize.parameters.grant.totalCap, "25000000");
    assert.equal(f.requests.authorize.parameters.grant.validAfter, "1000");
    assert.equal(f.requests.first.parameters.nonce, "0");
    assert.equal(f.requests.second.parameters.nonce, "1");
    assert.equal(f.requests.overTotal.parameters.nonce, "2");
    assert.equal(f.requests.afterRevocation.parameters.nonce, "2");
    assert.equal(f.requests.afterRevocation.parameters.bounty, "1000000");
    assert.equal(f.requests.withdraw.parameters.amount, "80000000");
    assert.equal(f.requests.withdraw.parameters.to, f.run.relayer);
    assert.equal(f.requests.revoke.parameters.nonce, "1");
    assert.equal(f.requests.withdraw.parameters.nonce, "2");
    assert.notEqual(f.requests.first.parameters.briefHash, f.requests.second.parameters.briefHash);
    assert.deepEqual(exerciseRequests(f.run), f.requests);
    for (const [name, request] of Object.entries(f.requests)) {
      if (name === "delegationId") continue;
      const signer = request.action === "post" ? f.session : f.owner;
      const envelope = signIntent(signer, request, f.trusted, 1800);
      assert.equal(envelope.digest, prepareIntent(request, f.trusted, 0).digest);
      assert.deepEqual(verifyIntent(envelope, f.trusted, 0), envelope.transaction);
    }
  } finally { f.owner.destroy(); f.session.destroy(); }
});

test("task evidence decodes actual task IDs from both contracts and rejects unrelated events", () => {
  const f = fixture();
  try {
    const envelope = signIntent(f.session, f.requests.first, f.trusted, 1800);
    const p = envelope.request.parameters;
    const taskId = 407n;
    const receipt = {
      transactionHash: id("mined task"), logs: [
        { address: context.account, ...accountABI.encodeEventLog("Posted", [p.id, taskId, envelope.digest, p.bounty]) },
        { address: context.board, ...boardABI.encodeEventLog("Posted", [taskId, context.account, p.bounty, p.deadline, p.briefHash, p.briefURI]) },
      ],
    };
    const task = postedTask(receipt, accountABI, boardABI, context, envelope);
    assert.equal(task.taskId, "407");
    assert.equal(task.transactionHash, receipt.transactionHash);
    const changed = structuredClone(receipt);
    changed.logs[1] = { address: context.board, ...boardABI.encodeEventLog("Posted", [408n, context.account, p.bounty, p.deadline, p.briefHash, p.briefURI]) };
    assert.throws(() => postedTask(changed, accountABI, boardABI, context, envelope));
    assert.throws(() => postedTask({ ...receipt, logs: [...receipt.logs, receipt.logs[0]] }, accountABI, boardABI, context, envelope), /one PQ account Posted/);
    assert.throws(() => postedTask({ ...receipt, logs: [receipt.logs[0]] }, accountABI, boardABI, context, envelope), /one TaskBoard Posted/);
  } finally { f.owner.destroy(); f.session.destroy(); }
});

test("durable evidence files are private, normalize public integer fields and never overwrite", async (t) => {
  const directory = await mkdtemp(join(tmpdir(), "pq-exercise-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const path = join(directory, "run.json");
  await saveExerciseRecord(path, { amount: 10n, absent: undefined, context });
  assert.equal((await stat(path)).mode & 0o777, 0o600);
  assert.deepEqual(await readExerciseRecord(path), { amount: "10", context });
  const original = await readFile(path);
  await assert.rejects(saveExerciseRecord(path, { amount: 20n }), { code: "EEXIST" });
  assert.deepEqual(await readFile(path), original);
  assert.deepEqual(await readdir(directory), ["run.json"]);
  const linkPath = join(directory, "linked.json");
  await symlink(path, linkPath);
  await assert.rejects(readExerciseRecord(linkPath), { code: "ELOOP" });
  await assert.rejects(saveExerciseRecord(linkPath, { amount: 30n }), { code: "EEXIST" });
  assert.deepEqual(await readFile(path), original);
});

test("exercise records reject permissive files, oversized content and nonprivate output directories", async (t) => {
  const directory = await mkdtemp(join(tmpdir(), "pq-exercise-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const path = join(directory, "run.json");
  await saveExerciseRecord(path, { ok: true });
  await chmod(path, 0o644);
  await assert.rejects(readExerciseRecord(path), /0600/);
  await chmod(path, 0o600);
  await writeFile(path, Buffer.alloc(1024 * 1024 + 1));
  await assert.rejects(readExerciseRecord(path), /size/);
  await chmod(directory, 0o755);
  await assert.rejects(saveExerciseRecord(join(directory, "next.json"), { ok: true }), /0700/);
});
