import assert from "node:assert/strict";
import { mkdir, mkdtemp, readFile, rm, stat, symlink, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { Transaction, Wallet, getCreateAddress, id, keccak256, toQuantity } from "ethers";
import { clearDeploymentLock, withDeploymentJournal } from "../sdk/deployment-journal.mjs";

const runtime = "0x60006000f3";
const init = "0x6005600c60003960056000f360006000f3";
const target = "0x1111111111111111111111111111111111111111";
const caps = { maxGasLimit: "1000000", maxFeePerGas: "1000000000", maxTotalCost: "10000000000000000" };

async function fixture(t) {
  const directory = await mkdtemp(join(tmpdir(), "pq-journal-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const path = join(directory, "deployment.json");
  const wallet = Wallet.createRandom();
  const identity = {
    chainId: "274630", relayer: wallet.address, ownerKeyHash: id("owner"), board: target,
    token: "0x2222222222222222222222222222222222222222", sourceHash: "a".repeat(64),
    sourceRevision: "b".repeat(40), profileHash: id("profile"),
  };
  const transactions = new Map(), receipts = new Map(), code = new Map([[target, runtime]]), blocks = new Map();
  let signs = 0, populations = 0, broadcasts = 0, attempts = 0;
  const sent = [];
  const provider = {
    nonce: 0, mode: "mine", chainId: 274630n, disconnected: false, codeQueries: [],
    async send(method, params = []) {
      if (this.disconnected) throw new Error("RPC disconnected at https://user:credential@rpc.invalid");
      if (method === "eth_chainId") return toQuantity(this.chainId);
      if (method === "eth_getTransactionCount") return toQuantity(this.nonce);
      if (method === "eth_gasPrice") return toQuantity(100000000n);
      if (method === "eth_getTransactionReceipt") {
        const receipt = receipts.get(params[0]);
        return receipt ? {
          ...receipt, transactionHash: receipt.hash, blockNumber: toQuantity(receipt.blockNumber),
          status: toQuantity(receipt.status), gasUsed: toQuantity(receipt.gasUsed),
        } : null;
      }
      if (method === "eth_getTransactionByHash") return transactions.get(params[0]) ?? null;
      if (method === "eth_getBlockByNumber") {
        const number = Number(BigInt(params[0]));
        return this.missingBlock ? null : { number: toQuantity(number), hash: blocks.get(number) };
      }
      if (method === "eth_getCode") {
        const [address, block] = params;
        this.codeQueries.push({ address, block });
        if (typeof block === "object") {
          assert.equal(block.requireCanonical, true);
          if (this.unsupported1898) throw new Error("Unsupported block selector");
          if (this.reorgBeforeCode) blocks.set(1, id("new canonical block"));
          assert([...blocks.values()].includes(block.blockHash), "block hash must be canonical");
          if (this.reorgAfterCode) blocks.set(1, id("new canonical block"));
          if (this.chainAfterCode) this.chainId = this.chainAfterCode;
        }
        return code.get(address) ?? "0x";
      }
      throw new Error(`Unexpected RPC ${method}`);
    },
    async getCode(address, block) { this.codeQueries.push({ address, block }); return code.get(address) ?? "0x"; },
    async getTransactionReceipt() { throw new Error("Use an uncached receipt RPC call"); },
    async getTransaction(hash) {
      if (this.disconnected) throw new Error("RPC disconnected");
      return transactions.get(hash) ?? null;
    },
    async broadcastTransaction(raw) {
      attempts++;
      const state = JSON.parse(await readFile(path, "utf8"));
      const stage = state.stages.find((entry) => entry.rawTransaction === raw);
      assert(stage, "signed transaction must be durable before broadcast");
      assert.equal((await stat(path)).mode & 0o777, 0o600);
      assert.equal((await stat(`${path}.lock`)).mode & 0o777, 0o600);
      if (this.mode === "before") throw new Error(`Rejected https://user:credential@rpc.invalid ${raw}`);
      broadcasts++;
      sent.push(raw);
      const tx = Transaction.from(raw);
      transactions.set(tx.hash, tx);
      this.nonce = Math.max(this.nonce, tx.nonce + 1);
      if (!["pending", "timeout"].includes(this.mode)) this.mine(tx.hash);
      if (this.mode === "after") { this.disconnected = true; throw new Error("Interrupted after broadcast"); }
      return { hash: tx.hash };
    },
    async waitForTransaction(hash) {
      if (this.mode === "timeout") throw Object.assign(new Error("Timed out waiting"), { code: "TIMEOUT" });
      return receipts.get(hash) ?? null;
    },
    mine(hash, status = 1) {
      const tx = transactions.get(hash);
      const contractAddress = tx.to === null ? getCreateAddress({ from: tx.from, nonce: tx.nonce }) : null;
      receipts.set(hash, {
        hash, blockHash: id(`block ${tx.nonce}`), blockNumber: tx.nonce + 1, from: tx.from,
        to: tx.to, contractAddress, status: this.mode === "revert" ? 0 : status, gasUsed: 50000n,
      });
      blocks.set(tx.nonce + 1, id(`block ${tx.nonce}`));
      if (contractAddress) code.set(contractAddress, this.mode === "wrong-code" ? "0x6001" : runtime);
    },
  };
  const signer = {
    provider,
    getAddress: async () => wallet.address,
    async populateTransaction(request) {
      populations++;
      return { ...request, gasLimit: 100000n };
    },
    async signTransaction(request) { signs++; return wallet.signTransaction(request); },
  };
  const options = { name: "helper", signer, data: init, expectedRuntimeHash: keccak256(runtime), limits: caps, timeoutMs: 10 };
  const run = (overrides = {}, changedIdentity = identity) => withDeploymentJournal(path, changedIdentity, (journal) => journal.deploy({ ...options, ...overrides }));
  return {
    path, wallet, identity, provider, signer, options, run, sent, receipts, transactions, code, blocks,
    counts: () => ({ signs, populations, broadcasts, attempts }),
    read: async () => JSON.parse(await readFile(path, "utf8")),
  };
}

test("signed deployments are saved before broadcast and verified stages resume without signing again", async (t) => {
  const f = await fixture(t);
  const first = await f.run();
  assert.equal(first.runtimeCodeHash, keccak256(runtime));
  assert.equal(first.creationCodeHash, keccak256(init));
  assert.equal(first.address, getCreateAddress({ from: f.wallet.address, nonce: 0 }));
  const second = await f.run({ name: "verifier", data: init + "00" });
  assert.equal(second.address, getCreateAddress({ from: f.wallet.address, nonce: 1 }));
  assert.deepEqual(await f.run(), first);
  assert.deepEqual(await f.run({ name: "verifier", data: init + "00" }), second);
  assert.deepEqual(f.counts(), { signs: 2, populations: 2, broadcasts: 2, attempts: 2 });
  const record = await f.read();
  assert.equal(record.stages.length, 2);
  assert(record.stages.every((entry) => entry.state === "verified"));
  assert(record.stages.every((entry) => entry.request.type === 0 && entry.request.gasPrice === "100000000"));
  assert(!JSON.stringify(record).includes(f.wallet.privateKey));
  assert(f.provider.codeQueries.some((query) => query.block?.blockHash === id("block 0") && query.block.requireCanonical));
  await withDeploymentJournal(f.path, f.identity, async (journal) => {
    assert.equal(journal.hasStage("helper"), true);
    assert.equal(journal.hasStage("missing"), false);
  });
});

test("interruption before broadcast resumes the exact persisted raw transaction", async (t) => {
  const f = await fixture(t);
  f.provider.mode = "before";
  await assert.rejects(f.run(), /Broadcast outcome is unknown/);
  const prepared = (await f.read()).stages[0];
  assert.equal(prepared.state, "prepared");
  assert.equal(f.counts().broadcasts, 0);
  f.provider.mode = "mine";
  const result = await f.run();
  assert.equal(result.transactionHash, prepared.transactionHash);
  assert.equal(f.sent[0], prepared.rawTransaction);
  assert.equal(f.counts().signs, 1);
});

test("interruption after broadcast discovers the mined transaction without rebroadcasting", async (t) => {
  const f = await fixture(t);
  f.provider.mode = "after";
  await assert.rejects(f.run(), /RPC eth_getTransactionReceipt failed/);
  assert.equal((await f.read()).stages[0].state, "prepared");
  f.provider.disconnected = false;
  f.provider.mode = "mine";
  await f.run();
  assert.deepEqual(f.counts(), { signs: 1, populations: 1, broadcasts: 1, attempts: 1 });
});

test("pending and timed out stages keep their nonce and raw bytes until mined", async (t) => {
  for (const mode of ["pending", "timeout"]) {
    const f = await fixture(t);
    f.provider.mode = mode;
    await assert.rejects(f.run(), /still pending|could not be confirmed/);
    const saved = (await f.read()).stages[0];
    assert.equal(saved.state, "submitted");
    await assert.rejects(f.run({ name: "next" }), /unfinished stage/);
    f.provider.mode = "mine";
    f.provider.mine(saved.transactionHash);
    await f.run();
    assert.equal((await f.read()).stages[0].rawTransaction, saved.rawTransaction);
    assert.equal(f.counts().signs, 1);
    assert.equal(f.counts().broadcasts, 1);
  }
});

test("modified journal nonce, request, hash, raw signature and source identity are rejected", async (t) => {
  const f = await fixture(t);
  f.provider.mode = "before";
  await assert.rejects(f.run(), /Broadcast outcome is unknown/);
  const original = await f.read();
  for (const mutate of [
    (r) => { r.stages[0].request.nonce++; },
    (r) => { r.stages[0].request.data += "00"; },
    (r) => { r.stages[0].request.to = target; },
    (r) => { r.stages[0].transactionHash = id("different"); },
    (r) => { r.stages[0].rawTransaction += "00"; },
    (r) => { r.identity.sourceHash = "c".repeat(64); },
    (r) => { r.stages[0].privateKey = "must not be accepted"; },
  ]) {
    const changed = structuredClone(original);
    mutate(changed);
    await writeFile(f.path, JSON.stringify(changed));
    await assert.rejects(f.run());
  }
  await writeFile(f.path, JSON.stringify(original));
  await assert.rejects(f.run({}, { ...f.identity, sourceRevision: "d".repeat(40) }), /identity\/source\/profile mismatch/);
  await assert.rejects(f.run({}, { ...f.identity, profileHash: id("changed profile") }), /identity\/source\/profile mismatch/);
  await assert.rejects(f.run({ data: init + "00" }), /parameters differ/);
  await assert.rejects(f.run({ expectedRuntimeHash: id("different runtime") }), /parameters differ/);
  await assert.rejects(f.run({ limits: { ...caps, maxGasLimit: "999999" } }), /parameters differ/);
  assert.equal(f.counts().signs, 1);
});

test("reverted and wrong-runtime transactions stop progression without a replacement", async (t) => {
  for (const mode of ["revert", "wrong-code"]) {
    const f = await fixture(t);
    f.provider.mode = mode;
    await assert.rejects(f.run(), /mined with a revert|runtime code differs/);
    const saved = (await f.read()).stages[0];
    assert.equal(saved.state, mode === "revert" ? "failed" : "mined");
    assert(saved.receipt);
    await assert.rejects(f.run(), /mined with a revert|runtime code differs/);
    await assert.rejects(f.run({ name: "next" }), /unfinished stage/);
    assert.equal(f.counts().signs, 1);
    assert.equal(f.counts().broadcasts, 1);
  }
});

test("source, chain, relayer and nonce conflicts fail before creating another signature", async (t) => {
  const f = await fixture(t);
  f.provider.chainId = 274663n;
  await assert.rejects(f.run(), /outside BrainChain testnet/);
  await assert.rejects(f.run({}, { ...f.identity, chainId: "274663" }), /Only BrainChain testnet/);
  assert.equal(f.counts().populations, 0);
  assert.equal(f.counts().signs, 0);
  f.provider.chainId = 274630n;
  f.provider.mode = "before";
  await assert.rejects(f.run(), /Broadcast outcome is unknown/);
  f.provider.nonce = 1;
  await assert.rejects(f.run(), /nonce is no longer available/);
  assert.equal(f.counts().signs, 1);
  await assert.rejects(f.run({}, { ...f.identity, relayer: Wallet.createRandom().address }), /identity\/source\/profile mismatch/);
});

test("gas, fee and cumulative caps are checked before signing", async (t) => {
  const f = await fixture(t);
  for (const [field, value, message] of [
    ["maxGasLimit", "99999", /gas cap/],
    ["maxFeePerGas", "99999999", /fee cap/],
    ["maxTotalCost", "9999999999999", /cumulative testnet budget/],
    ["maxTotalCost", "10000000000000001", /0.01 test ETH/],
  ]) await assert.rejects(f.run({ limits: { ...caps, [field]: value } }), message);
  assert.equal(f.counts().signs, 0);
  const limited = { ...caps, maxTotalCost: "15000000000000" };
  await f.run({ limits: limited });
  await assert.rejects(f.run({ name: "next", limits: limited }), /cumulative testnet budget/);
  assert.equal(f.counts().signs, 1);
});

test("zero-value calls bind the target and runtime and resume the same submitted action", async (t) => {
  const f = await fixture(t);
  const run = (overrides = {}) => withDeploymentJournal(f.path, f.identity, (journal) => journal.submit({ ...f.options, name: "withdraw-" + "a".repeat(64), to: target, data: "0x12345678", ...overrides }));
  const result = await run();
  assert.equal(result.address, target);
  assert.equal((await f.read()).stages[0].request.value, "0");
  assert.equal((await f.read()).stages[0].receipt.contractAddress, null);
  await run();
  assert.equal(f.counts().signs, 1);
  f.code.set(f.identity.token, runtime);
  await assert.rejects(run({ to: f.identity.token }), /parameters differ/);
  f.code.set(target, "0x6001");
  await assert.rejects(run(), /Target runtime code/);
  assert.equal(f.counts().broadcasts, 1);
});

test("a failed durable write poisons the open journal before any broadcast", async (t) => {
  const f = await fixture(t);
  const sign = f.signer.signTransaction;
  f.signer.signTransaction = async (request) => {
    const raw = await sign(request);
    await rm(f.path);
    await mkdir(f.path);
    return raw;
  };
  await withDeploymentJournal(f.path, f.identity, async (journal) => {
    await assert.rejects(journal.deploy(f.options), /EISDIR|ENOTDIR/);
    await assert.rejects(journal.deploy(f.options), /operation failed/);
  });
  assert.equal(f.counts().signs, 1);
  assert.equal(f.counts().broadcasts, 0);
});

test("exclusive locks require an explicit matching ID and cannot be cleared while active", async (t) => {
  const f = await fixture(t);
  let lock;
  await withDeploymentJournal(f.path, f.identity, async () => {
    lock = JSON.parse(await readFile(`${f.path}.lock`, "utf8"));
    await assert.rejects(f.run(), /is locked/);
    await assert.rejects(clearDeploymentLock(f.path, "0".repeat(32)), /Lock ID differs/);
    await assert.rejects(clearDeploymentLock(f.path, lock.id), /still running/);
  });
  await assert.rejects(stat(`${f.path}.lock`), { code: "ENOENT" });
  await writeFile(`${f.path}.lock`, JSON.stringify({ ...lock, pid: 2147483647 }), { mode: 0o600 });
  await assert.rejects(f.run(), /is locked/);
  await clearDeploymentLock(f.path, lock.id);
  await f.run();
});

test("oversized and symlinked journals are rejected without touching their targets", async (t) => {
  const f = await fixture(t);
  await writeFile(f.path, " ".repeat(1024 * 1024 + 1), { mode: 0o600 });
  await assert.rejects(f.run(), /size exceeds/);
  await rm(f.path);
  const other = `${f.path}.other`;
  await writeFile(other, "unchanged", { mode: 0o600 });
  await symlink(other, f.path);
  await assert.rejects(f.run());
  assert.equal(await readFile(other, "utf8"), "unchanged");
  assert.equal(f.counts().signs, 0);
});

test("reorganizations and an independently advanced relayer nonce require inspection", async (t) => {
  const f = await fixture(t);
  await f.run();
  const saved = (await f.read()).stages[0];
  f.provider.nonce = 2;
  await assert.rejects(f.run({ name: "next" }), /nonce changed outside/);
  const original = f.receipts.get(saved.transactionHash);
  f.receipts.delete(saved.transactionHash);
  await assert.rejects(f.run(), /no longer confirmed/);
  f.receipts.set(saved.transactionHash, { ...original, blockHash: id("reorganized block") });
  await assert.rejects(f.run(), /receipt changed/);
  assert.equal(f.counts().broadcasts, 1);
});

test("call receipts cannot be verified across a reorganization even when the target code survives", async (t) => {
  for (const timing of ["reorgBeforeCode", "reorgAfterCode"]) {
    const f = await fixture(t);
    f.provider[timing] = true;
    const run = () => withDeploymentJournal(f.path, f.identity, (journal) => journal.submit({ ...f.options, to: target, data: "0x12345678" }));
    await assert.rejects(run(), /eth_getCode failed|no longer canonical/);
    assert.equal((await f.read()).stages[0].state, "mined");
    assert.equal(f.code.get(target), runtime);
    assert.equal(f.counts().broadcasts, 1);
  }
});

test("resuming a verified receipt rechecks canonicality and blocks dependent stages", async (t) => {
  const f = await fixture(t);
  await f.run();
  f.provider.reorgAfterCode = true;
  await assert.rejects(f.run(), /no longer canonical/);
  await assert.rejects(f.run({ name: "next" }), /no longer canonical/);
  assert.equal(f.counts().signs, 1);
});

test("missing canonical blocks, unsupported EIP-1898 and chain changes fail closed", async (t) => {
  for (const [mode, value, message] of [
    ["missingBlock", true, /no longer canonical/],
    ["unsupported1898", true, /eth_getCode failed/],
    ["chainAfterCode", 274663n, /outside BrainChain testnet/],
  ]) {
    const f = await fixture(t);
    f.provider[mode] = value;
    await assert.rejects(f.run(), message);
    assert.equal((await f.read()).stages[0].state, "mined");
    assert(!f.provider.codeQueries.some((query) => typeof query.block === "number"));
    assert.equal(f.counts().broadcasts, 1);
  }
});

test("broadcast and RPC failures never echo remote endpoint credentials or raw transactions", async (t) => {
  for (const mode of ["before", "after"]) {
    const f = await fixture(t);
    f.provider.mode = mode;
    let failure;
    try { await f.run(); } catch (error) { failure = error; }
    assert(failure);
    const stage = (await f.read()).stages[0];
    assert(!failure.message.includes("credential"));
    assert(!failure.message.includes("rpc.invalid"));
    assert(!failure.message.includes(stage.rawTransaction));
    if (mode === "before") assert.equal(failure.message, `Broadcast outcome is unknown for ${stage.transactionHash}; resume with this journal`);
  }
});

test("before-broadcast validation reruns only for unknown transactions and cannot mutate the request", async (t) => {
  const f = await fixture(t);
  let checks = 0;
  const beforeBroadcast = async ({ request, transactionHash }) => {
    checks++;
    assert.equal(request.data, init);
    assert.equal(transactionHash, (await f.read()).stages[0].transactionHash);
    request.data = "0x";
  };
  f.provider.mode = "before";
  await assert.rejects(f.run({ beforeBroadcast }), /Broadcast outcome is unknown/);
  f.provider.mode = "mine";
  await f.run({ beforeBroadcast });
  await f.run({ beforeBroadcast });
  assert.equal(checks, 2);
  assert.equal(Transaction.from(f.sent[0]).data, init);

  const other = await fixture(t);
  await assert.rejects(other.run({ beforeBroadcast: async () => { other.provider.chainId = 274663n; } }), /outside BrainChain testnet/);
  assert.equal(other.counts().broadcasts, 0);
  assert.equal((await other.read()).stages[0].state, "prepared");
});
