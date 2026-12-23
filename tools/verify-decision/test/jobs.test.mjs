import assert from "node:assert/strict";
import { execFile, spawnSync } from "node:child_process";
import { createServer } from "node:http";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";

import { encodeAbiParameters, encodeEventTopics, hashTypedData, keccak256, parseAbi, toBytes, toHex, zeroAddress } from "viem";
import { privateKeyToAccount } from "viem/accounts";

import { canonicalStringify } from "../dist/canonical.js";
import { APPEAL_HOOK, EVALUATOR, JOBS, verifyJob } from "../dist/jobs.js";
import { outcomeOf } from "../dist/verify.js";

const YES = `0x${"0".repeat(63)}1`;
const NO = `0x${"0".repeat(64)}`;
const CLIENT = "0x00000000000000000000000000000000000000C1";
const PROVIDER = "0x00000000000000000000000000000000000000b2";
const STRANGER = "0x4444444444444444444444444444444444444444";
const USDC = "0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913";
const BRAIN = privateKeyToAccount(`0x${"b1".repeat(32)}`).address;
const TX = `0x${"5e".repeat(32)}`;
const JOB = 7n;
const BRIEF = "Count the words in the file.\n";
const RESULT = "Twelve.";
const BUDGET = 10_000_000n;
const BOND = 1_000_000n;
const DECIDED = 1_798_000_000n;
const DAY = 86_400;
const HEAD = { number: 40_000_000n, timestamp: DECIDED + 30n * 86_400n };

const active = { key: "v3-7", release: "3.7.0", fromBlock: 1, board: "0x1111111111111111111111111111111111111111", log: "0x2222222222222222222222222222222222222222", executor: "0x3333333333333333333333333333333333333333" };
const retired = { ...active, key: "v3-6", release: "3.6.0", log: "0x5555555555555555555555555555555555555555" };
const network = { chainId: 274663, name: "BrainChain mainnet", rpc: "http://unused", sets: [active, retired] };

const events = parseAbi([
  "event Decided(address indexed jobContract, uint256 indexed jobId, uint256 indexed decisionId, bool appeal, bool completes, uint16 confidenceBps)",
  "event Settled(address indexed jobContract, uint256 indexed jobId, uint256 indexed decisionId, bool completed)",
  "event JobCompleted(uint256 indexed jobId, address indexed evaluator, bytes32 reason)",
  "event JobRejected(uint256 indexed jobId, address indexed rejector, bytes32 reason)",
  "event PaymentReleased(uint256 indexed jobId, address indexed recipient, uint256 amount)",
  "event Refunded(uint256 indexed jobId, address indexed client, uint256 amount)",
  "event BondSettled(uint256 indexed jobId, address indexed to, uint256 bond)",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
]);
const log = (address, eventName, args) => {
  const { inputs } = events.find((e) => e.name === eventName);
  const data = inputs.filter((i) => !i.indexed);
  return { address, topics: encodeEventTopics({ abi: events, eventName, args }), data: encodeAbiParameters(data, data.map((i) => args[i.name])) };
};

const digestOf = (message) =>
  hashTypedData({
    domain: { name: "BrainChain ERC-8183 Evaluator", version: "1", chainId: 8453, verifyingContract: EVALUATOR },
    primaryType: "Decision",
    types: {
      Decision: [
        ["jobContract", "address"], ["jobId", "uint256"], ["deliverable", "bytes32"], ["appeal", "bool"], ["accept", "bool"],
        ["confidenceBps", "uint16"], ["logChainId", "uint256"], ["decisionLog", "address"], ["decisionId", "uint256"],
      ].map(([name, type]) => ({ name, type })),
    },
    message,
  });

/** A paid grade as the brain records one, on one of two levels, decided by Jev alone. */
function graded(id, { accept = true, bps = 9000, brief = BRIEF, result = RESULT, set = active, state = {} } = {}) {
  const paid = accept ? bps / 10_000 : 1 - bps / 10_000;
  const grade = BigInt(keccak256(toHex(id)));
  const record = {
    kind: "grade",
    subject: grade.toString(),
    request: {
      state: canonicalStringify({ task: { brief: `Work delivered outside BrainChain, sent in for a grade. Nobody was hired here; judge the result against the brief below.\n\n${brief.trim()}` }, result, ...state }),
      questions: { decision: { type: "score", instructions: "i", criteria: ["Bad", "Good"] } },
    },
    model: "jev",
    answer: accept ? "accept" : "reject",
    confidence: bps / 10_000,
    jevPaid: paid,
    passFrom: 1,
    probabilities: { 0: 1 - paid, 1: paid },
  };
  const decision = {
    kind: 2,
    subject: keccak256(encodeAbiParameters([{ type: "string" }, { type: "bytes32" }], ["x402-grade", toHex(grade, { size: 32 })])),
    inputHash: keccak256(toBytes(canonicalStringify(record.request))),
    answer: accept ? YES : NO,
    confidenceBps: bps,
    recordedAt: DECIDED - 60n,
  };
  return { id, set, accept, bps, decision, body: JSON.stringify(record) };
}

function brainchain(decisions, { brain = BRAIN } = {}) {
  const find = (address, id) => decisions.find((d) => d.set.log === address && d.id === id);
  const client = {
    transport: { url: "http://127.0.0.1:1" },
    getBlock: async () => ({ timestamp: DECIDED - 86_400n }),
    getTransaction: async () => ({ from: brain }),
    readContract: async ({ functionName, address, args }) => {
      if (functionName === "count") return decisions.filter((d) => d.set.log === address).reduce((most, d) => (d.id > most ? d.id : most), 0n);
      if (functionName === "get") return find(address, args[0])?.decision ?? { ...decisions[0].decision, answer: NO, confidenceBps: 0 };
      if (functionName === "brain") return brain;
      throw new Error(`unexpected read ${functionName}`);
    },
    getContractEvents: async ({ eventName, address, args }) => {
      if (eventName === "BrainSet") return [{ args: { brain }, blockNumber: 1n, logIndex: 0 }];
      const d = eventName === "Recorded" ? find(address, args.id) : undefined;
      if (!d) return [];
      return [{ args: { id: d.id, ...d.decision, payloadHash: keccak256(toBytes(d.body)), payloadURI: d.uri ?? `data:application/json;base64,${Buffer.from(d.body).toString("base64")}` }, blockNumber: 900n, transactionHash: TX }];
    },
  };
  return { client, network, set: active, briefs: new Map(), offline: true };
}

const signed = (d, deliverable, appeal = false) =>
  digestOf({ jobContract: JOBS, jobId: JOB, deliverable, appeal, accept: d.accept, confidenceBps: d.bps, logChainId: 274663n, decisionLog: d.set.log, decisionId: d.id });

/** A job on Base that `first` decided, and `ruling` after an appeal, as the contracts leave it. The overrides break one thing at a time. */
function onBase(first, { ruling, status, deliverable = keccak256(toHex(RESULT)), job = {}, hold = {}, judgment = {}, logs = (all) => all, span, reads = [] } = {}) {
  const completes = first.accept && first.bps >= 8000;
  const confident = ruling && ruling.bps >= 8000;
  const outcome = confident ? ruling.accept : completes;
  const appellant = completes ? CLIENT : PROVIDER;
  const last = ruling ?? first;
  const to = outcome ? PROVIDER : CLIENT;
  const bondTo = confident && ruling.accept === completes ? (appellant === CLIENT ? PROVIDER : CLIENT) : appellant;
  const settling = [
    ...(ruling ? [log(EVALUATOR, "Decided", { jobContract: JOBS, jobId: JOB, decisionId: ruling.id, appeal: true, completes: outcome, confidenceBps: ruling.bps })] : []),
    log(EVALUATOR, "Settled", { jobContract: JOBS, jobId: JOB, decisionId: last.id, completed: outcome }),
    log(USDC, "Transfer", { from: JOBS, to, value: BUDGET }),
    log(JOBS, outcome ? "PaymentReleased" : "Refunded", outcome ? { jobId: JOB, recipient: to, amount: BUDGET } : { jobId: JOB, client: to, amount: BUDGET }),
    log(JOBS, outcome ? "JobCompleted" : "JobRejected", { jobId: JOB, evaluator: EVALUATOR, rejector: EVALUATOR, reason: signed(last, deliverable, ruling !== undefined) }),
    ...(ruling ? [log(USDC, "Transfer", { from: APPEAL_HOOK, to: bondTo, value: BOND }), log(APPEAL_HOOK, "BondSettled", { jobId: JOB, to: bondTo, bond: BOND })] : []),
  ];
  const settledAt = HEAD.number - 1_000_000n;
  return {
    getBlock: async ({ blockNumber = HEAD.number } = {}) => ({ number: blockNumber, timestamp: HEAD.timestamp - (HEAD.number - blockNumber) * 2n }),
    getLogs: async ({ address, args, fromBlock, toBlock }) => {
      reads.push([fromBlock, toBlock]);
      assert.deepEqual([address, args], [EVALUATOR, { jobContract: JOBS, jobId: JOB }]);
      if (span && toBlock - fromBlock >= span) throw new Error("block range too large");
      return fromBlock <= settledAt && settledAt <= toBlock ? [{ transactionHash: TX }] : [];
    },
    getTransactionReceipt: async ({ hash }) => {
      assert.equal(hash, TX);
      return { blockNumber: settledAt, logs: logs(settling) };
    },
    readContract: async ({ functionName }) => {
      const answers = {
        getJob: { client: CLIENT, status: status ?? (outcome ? 3 : 4), provider: PROVIDER, evaluator: EVALUATOR, budget: BUDGET, hook: APPEAL_HOOK, paymentToken: USDC, description: BRIEF, settledAmount: 0n, payoutReceiver: zeroAddress, ...job },
        holdOf: { stage: 5, completes, window: DAY, rulingPeriod: 2 * DAY, token: USDC, bond: BOND, deliverable, decidedAt: DECIDED, appealedAt: ruling ? DECIDED + 3600n : 0n, appellant: ruling ? appellant : zeroAddress, ...hold },
        judgmentOf: { decided: true, completes, signer: BRAIN, decisionId: first.id, digest: signed(first, deliverable), ...judgment },
        minConfidenceBps: 8000,
        symbol: "USDC",
        decimals: 6,
      };
      return answers[functionName];
    },
  };
}

const statusOf = (report) => Object.fromEntries(report.checks.map((c) => [c.name, c.status]));
const line = (checks, name) => checks.find((c) => c.name === name)?.message;
const failing = (report) => [...report.checks, ...report.decisions.flatMap((d) => d.checks)].filter((c) => c.status === "fail" || c.status === "error").map((c) => c.name);
const overturned = { appellant: "client", outcome: "complete", firstDecision: { decision: "41", answer: "accept", confidence: 0.9 } };
const run = (first, options = {}, chain) => verifyJob(brainchain([first, ...(options.ruling ? [options.ruling] : [])], chain), onBase(first, options), JOB);

describe("an ERC-8183 job on Base checked against the decisions that settled it", () => {
  it("passes a job completed on its first decision", async () => {
    const report = await run(graded(41n));
    assert.deepEqual(failing(report), []);
    assert.deepEqual(statusOf(report), { job: "ok", decision: "ok", signer: "ok", outcome: "ok", settled: "ok", paid: "ok" });
    assert.equal(line(report.checks, "paid"), "10 USDC went from the job contract to the provider's side, 0x0000…00b2");
    assert.deepEqual(report.decisions.map((d) => [d.id, d.role, d.set]), [[41, "first decision", "v3-7"]]);
    const own = report.decisions[0].checks;
    assert.match(line(own, "job-brief"), /quotes the job's description/);
    assert.match(line(own, "job-result"), /hashes to the deliverable/);
    assert.equal(own.some((c) => c.name === "threshold" || c.name === "job-appeal"), false);
    assert.deepEqual([report.job.status, report.job.settledIn, report.job.budget], ["completed", TX, "10000000"]);
  });

  it("refunds the client on a reject, and on an accept under the bar", async () => {
    for (const first of [graded(41n, { accept: false }), graded(41n, { bps: 7900 })]) {
      const report = await run(first);
      assert.deepEqual(failing(report), []);
      assert.match(line(report.checks, "settled"), /it rejects the job/);
      assert.match(line(report.checks, "paid"), /to the client, 0x0000…00C1$/);
    }
  });

  it("holds a refused job's record to the brief alone, since its host serves it without the work", async () => {
    const first = graded(41n, { accept: false });
    const copy = JSON.parse(first.body);
    copy.request.state = canonicalStringify({ ...JSON.parse(copy.request.state), result: "[withheld until the work is accepted]" });
    const host = createServer((_, response) => response.writeHead(200, { "x-brainchain-withheld": "result" }).end(JSON.stringify(copy)));
    await new Promise((resolve) => host.listen(0, "127.0.0.1", resolve));
    try {
      const report = await verifyJob(brainchain([{ ...first, uri: `http://127.0.0.1:${host.address().port}/record.json` }]), onBase(first), JOB);
      assert.deepEqual(failing(report), []);
      const [{ checks, withheld }] = report.decisions;
      assert.equal(withheld, true);
      assert.deepEqual(["job-brief", "job-result"].map((name) => checks.find((c) => c.name === name).status), ["ok", "skip"]);
      assert.equal(statusOf(report).paid, "ok");
    } finally {
      host.close();
    }
  });

  it("finds a decision in a retired set by its digest, where the active set holds the same id", async () => {
    const old = graded(41n, { set: retired });
    const report = await verifyJob(brainchain([graded(41n, { bps: 9500 }), old]), onBase(old), JOB);
    assert.deepEqual(failing(report), []);
    assert.equal(report.decisions[0].set, "v3-6");
  });

  it("follows an appeal to its ruling, and the bond to the side it is due", async () => {
    const first = graded(41n);
    for (const [ruling, settled, bond] of [
      [{ accept: false }, /it rejects the job/, /back to the client/],
      [{ accept: true }, /it completes the job/, /to the side that won, 0x0000…00b2/],
      [{ accept: false, bps: 6000 }, /it completes the job/, /back to the client/],
    ]) {
      const report = await run(first, { ruling: graded(42n, { ...ruling, state: { jobAppeal: overturned } }) });
      assert.deepEqual(failing(report), []);
      assert.match(line(report.checks, "settled"), settled);
      assert.match(line(report.checks, "bond"), bond);
      assert.deepEqual(report.decisions.map((d) => d.role), ["first decision", "ruling"]);
      assert.equal(line(report.decisions[1].checks, "job-appeal"), "job appeal: the judges were shown the client's appeal of decision 41");
    }
    const low = await run(first, { ruling: graded(42n, { accept: false, bps: 6000, state: { jobAppeal: overturned } }) });
    assert.match(line(low.checks, "ruling"), /under the bar of 80%, so the first decision stands/);
  });

  it("lets the first decision settle an appeal nobody ruled on, with the bond back", async () => {
    const logs = (all) => [...all, log(USDC, "Transfer", { from: APPEAL_HOOK, to: CLIENT, value: BOND }), log(APPEAL_HOOK, "BondSettled", { jobId: JOB, to: CLIENT, bond: BOND })];
    const report = await run(graded(41n), { hold: { appellant: CLIENT, appealedAt: DECIDED + 60n }, logs });
    assert.deepEqual(failing(report), []);
    assert.match(line(report.checks, "bond"), /back to the client/);
  });

  it("says what a decided job still waits on, without reading as settled", async () => {
    const open = await run(graded(41n), { status: 2 });
    assert.equal(statusOf(open).settled, "skip");
    assert.match(line(open.checks, "settled"), /not yet\. The client can appeal until 2026-12-24 04:26:40 UTC/);
    const appealed = await run(graded(41n), { status: 2, hold: { appellant: CLIENT, appealedAt: DECIDED } });
    assert.match(line(appealed.checks, "settled"), /The client appealed, and the ruling is due by 2026-12-25 04:26:40 UTC/);
    const expired = await run(graded(41n), { status: 5 });
    assert.match(line(expired.checks, "settled"), /expired before the decision settled it/);
    assert.deepEqual(failing(expired), []);
  });

  it("fails a decision signed otherwise than BrainChain recorded it", async () => {
    const first = graded(41n);
    for (const lie of [{ ...first, bps: 9999 }, { ...first, accept: false }, { ...first, id: 40n }]) {
      const report = await run(first, { judgment: { decisionId: lie.id, digest: signed(lie, keccak256(toHex(RESULT))) } });
      assert.deepEqual(failing(report), ["decision"]);
      assert.equal(report.decisions.length, 0);
    }
  });

  it("fails a key that was never the brain, and an outcome the bar does not give", async () => {
    assert.deepEqual(failing(await run(graded(41n), { judgment: { signer: STRANGER } })), ["signer"]);
    assert.ok(failing(await run(graded(41n), { judgment: { completes: false } })).includes("outcome"));
  });

  it("fails a grade of another brief, other work or no appeal", async () => {
    assert.deepEqual(failing(await run(graded(41n, { brief: "Count the lines." }))), ["job-brief"]);
    assert.deepEqual(failing(await run(graded(41n, { result: "Thirteen." }))), ["job-result"]);
    assert.deepEqual(failing(await run(graded(41n, { state: { jobAppeal: overturned } }))), ["job-appeal"]);
    assert.deepEqual(failing(await run(graded(41n), { ruling: graded(42n) })), ["job-appeal"]);
    const other = { ...overturned, firstDecision: { ...overturned.firstDecision, decision: "40" } };
    assert.deepEqual(failing(await run(graded(41n), { ruling: graded(42n, { state: { jobAppeal: other } }) })), ["job-appeal"]);
  });

  it("hashes a result that looks like hex as text, as its provider did", async () => {
    const result = "0x12ab";
    assert.deepEqual(failing(await run(graded(41n, { result }), { deliverable: keccak256(toHex(result)) })), []);
  });

  it("fails a settlement on other terms, or money that went elsewhere", async () => {
    const first = graded(41n);
    const swap = (name, ...with_) => (all) => all.flatMap((l) => (l.topics[0] === encodeEventTopics({ abi: events, eventName: name })[0] ? with_ : [l]));
    const cases = [
      [swap("JobCompleted", log(JOBS, "JobCompleted", { jobId: JOB, evaluator: EVALUATOR, reason: NO })), ["settled"]],
      [swap("Settled", log(EVALUATOR, "Settled", { jobContract: JOBS, jobId: JOB, decisionId: 40n, completed: true })), ["settled"]],
      [swap("Settled", log(EVALUATOR, "Settled", { jobContract: JOBS, jobId: 8n, decisionId: 41n, completed: true })), ["settled"]],
      [swap("Settled", log(STRANGER, "Settled", { jobContract: JOBS, jobId: JOB, decisionId: 41n, completed: true })), ["settled"]],
      [swap("PaymentReleased"), ["paid"]],
      [swap("PaymentReleased", log(JOBS, "PaymentReleased", { jobId: JOB, recipient: STRANGER, amount: BUDGET })), ["paid"]],
      [swap("Transfer"), ["paid"]],
      [swap("Transfer", log(STRANGER, "Transfer", { from: JOBS, to: PROVIDER, value: BUDGET })), ["paid"]],
      [(all) => [...all, log(JOBS, "Refunded", { jobId: JOB, client: CLIENT, amount: 1n })], ["paid"]],
    ];
    for (const [logs, names] of cases) assert.deepEqual(failing(await run(first, { logs })), names, names[0]);
    const ruling = graded(42n, { state: { jobAppeal: overturned } });
    const kept = await run(first, { ruling, logs: swap("BondSettled", log(APPEAL_HOOK, "BondSettled", { jobId: JOB, to: CLIENT, bond: BOND })) });
    assert.deepEqual(failing(kept), ["bond"]);
    const forged = await run(first, { ruling, logs: swap("JobCompleted", log(JOBS, "JobCompleted", { jobId: JOB, evaluator: EVALUATOR, reason: NO })) });
    assert.deepEqual(failing(forged), ["ruling"]);
  });

  it("takes a payout receiver as the provider's side, and a job with nothing left to pay", async () => {
    const elsewhere = (all) => all.map((l) => (l.topics[2]?.endsWith("b2") && l.address !== EVALUATOR ? { ...l, topics: [l.topics[0], l.topics[1], `0x${"0".repeat(24)}${STRANGER.slice(2)}`] } : l));
    assert.deepEqual(failing(await run(graded(41n), { logs: elsewhere })), ["paid"]);
    assert.deepEqual(failing(await run(graded(41n), { logs: elsewhere, job: { payoutReceiver: STRANGER } })), []);
    const paidAhead = (all) => all.filter((l) => l.address !== USDC && l.topics[0] !== encodeEventTopics({ abi: events, eventName: "PaymentReleased" })[0]);
    assert.deepEqual(failing(await run(graded(41n), { logs: paidAhead, job: { settledAmount: BUDGET } })), []);
  });

  it("starts at the first decision's block and narrows its search to what the RPC serves", async () => {
    const reads = [];
    const report = await run(graded(41n), { span: 10_000n, reads });
    assert.deepEqual(failing(report), []);
    // 30 days at a block every two seconds.
    assert.equal(reads[0][0], HEAD.number - 1_296_000n);
    assert.ok(reads.slice(1).every(([from, to]) => to - from < 10_000n));
    const refused = await run(graded(41n), { span: 1n });
    assert.deepEqual([statusOf(refused).settled, outcomeOf([refused])], ["error", "unverified"]);
    assert.match(line(refused.checks, "settled"), /could not be read: block range too large/);
  });

  it("throws for a job it has nothing to check on", async () => {
    await assert.rejects(run(graded(41n), { job: { client: zeroAddress } }), /holds no job 7$/);
    await assert.rejects(run(graded(41n), { job: { evaluator: STRANGER } }), /names the evaluator 0x4444.*not BrainChain's/);
    await assert.rejects(run(graded(41n), { status: 2, judgment: { decided: false } }), /has made no decision on job 7, which is submitted$/);
  });
});

describe("--job on the command line", () => {
  const cli = fileURLToPath(new URL("../dist/cli.js", import.meta.url));

  it("refuses a command line it cannot run", () => {
    for (const [args, message] of [
      [["testnet", "--job", "1"], /^BrainChain judges ERC-8183 jobs on Base from mainnet only, so --job reads mainnet\n$/],
      [["mainnet", "--job", "0"], /^A job id is a whole number from 1/],
      [["mainnet", "--job", "1", "--set", "v3-6"], /^--job takes only --rpc, --base-rpc, --payment-rpc, --offline and --json, not --set/],
      [["mainnet", "1", "--base-rpc", "https://base.example"], /^A decision id takes only .* not --base-rpc/],
      [["mainnet", "--job", "1", "--base-rpc", "base"], /^--base-rpc needs an http or https URL\n$/],
      [["mainnet", "--job", "1", "--task", "1"], /^Check one thing at a time/],
      [["desk-order", TX, "--job", "1"], /^desk-order takes only --quote, --rpc and --json, not --job/],
    ]) {
      const { status, stderr } = spawnSync(process.execPath, [cli, ...args], { encoding: "utf8" });
      assert.equal(status, 2, args.join(" "));
      assert.match(stderr, message, args.join(" "));
    }
  });

  it("exits 2 when the Base RPC serves another chain", async () => {
    const serve = async (chainId) => {
      const server = createServer((request, response) => {
        let text = "";
        request.on("data", (chunk) => (text += chunk));
        request.on("end", () => response.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify({ jsonrpc: "2.0", id: JSON.parse(text).id, result: chainId })));
      });
      await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
      return server;
    };
    const [brainchain, other] = await Promise.all([serve("0x430e7"), serve("0x1")]);
    const url = (server) => `http://127.0.0.1:${server.address().port}`;
    try {
      const { code, stderr } = await new Promise((resolve) => execFile(process.execPath, [cli, "mainnet", "--job", "1", "--rpc", url(brainchain), "--base-rpc", url(other)], (error, stdout, stderr) => resolve({ code: error?.code ?? 0, stderr })));
      assert.equal(stderr, "The Base RPC serves chain 1, not Base (8453)\n");
      assert.equal(code, 2);
    } finally {
      brainchain.close();
      other.close();
    }
  });
});
