import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { describe, it } from "node:test";
import { fileURLToPath } from "node:url";

import { concat, encodeAbiParameters, encodeEventTopics, encodeFunctionData, keccak256, pad, parseAbi, toBytes, toHex, TransactionReceiptNotFoundError, zeroAddress } from "viem";
import { privateKeyToAccount } from "viem/accounts";

import { canonicalStringify } from "../dist/canonical.js";
import { ESCROW, paymentId, verifyPayment } from "../dist/payments.js";
import { outcomeOf } from "../dist/verify.js";

const YES = `0x${"0".repeat(63)}1`;
const NO = `0x${"0".repeat(64)}`;
const PAYER = "0x00000000000000000000000000000000000000C1";
const SELLER = "0x00000000000000000000000000000000000000b2";
const TREASURY = "0x00000000000000000000000000000000000000f3";
const STRANGER = "0x4444444444444444444444444444444444444444";
const USDC = "0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913";
const CONTRACT = "0x7777777777777777777777777777777777777777";
const STORE = "0x8888888888888888888888888888888888888888";
const brain = privateKeyToAccount(`0x${"b1".repeat(32)}`);
const other = privateKeyToAccount(`0x${"b2".repeat(32)}`);
const TX = `0x${"5e".repeat(32)}`;
const PRICE = 1_000_000n;
const CLOSES = 1_798_000_000;
const TASK = 12n;

const active = { key: "v3-7", release: "3.7.0", fromBlock: 1, board: "0x1111111111111111111111111111111111111111", log: "0x2222222222222222222222222222222222222222", executor: "0x3333333333333333333333333333333333333333" };
const retired = { ...active, key: "v3-6", release: "3.6.0", log: "0x5555555555555555555555555555555555555555", board: "0x6666666666666666666666666666666666666666" };
const network = { chainId: 274663, name: "BrainChain mainnet", rpc: "http://unused", sets: [active, retired] };

const INFO = "(address operator, address payer, address receiver, address token, uint120 maxAmount, uint48 preApprovalExpiry, uint48 authorizationExpiry, uint48 refundExpiry, uint16 minFeeBps, uint16 maxFeeBps, address feeReceiver, uint256 salt)";
const SIGNED = "(bytes24 task, bytes32 paymentInfoHash, bool accepted, bool isFinal, uint16 confidenceBps, uint256 decisionId, address decisionLog)";
const STAGE_SIGNED = "(bytes24 task, bytes32 paymentInfoHash, uint8 stage, bool accepted, bool isFinal, uint16 confidenceBps, uint256 decisionId, address decisionLog)";
const judged = parseAbi([
  `function capture(${INFO} info, ${SIGNED} decision, bytes signature)`,
  `function void(${INFO} info, ${SIGNED} decision, bytes signature)`,
  "event Captured(bytes32 indexed paymentInfoHash, bytes24 indexed task, uint256 indexed decisionId, address decisionLog, uint256 amount, uint256 fee)",
  "event Voided(bytes32 indexed paymentInfoHash, bytes24 indexed task, uint256 indexed decisionId, address decisionLog)",
]);
const staged = parseAbi([
  `function capture(${INFO} info, ${STAGE_SIGNED} decision, bytes signature)`,
  `function refuse(${INFO} info, ${STAGE_SIGNED} decision, bytes signature)`,
  "event Captured(bytes32 indexed paymentInfoHash, bytes24 indexed task, uint256 indexed decisionId, uint8 stage, address decisionLog, uint256 amount, uint256 fee)",
  "event Refused(bytes32 indexed paymentInfoHash, bytes24 indexed task, uint256 indexed decisionId, uint8 stage, address decisionLog, uint256 amount)",
  "event Voided(bytes32 indexed paymentInfoHash, uint256 amount)",
]);
const escrow = parseAbi([
  "event PaymentCaptured(bytes32 indexed paymentInfoHash, uint256 amount, uint256 feeAmount, address feeReceiver)",
  "event PaymentVoided(bytes32 indexed paymentInfoHash, uint256 amount)",
  "event PaymentReclaimed(bytes32 indexed paymentInfoHash, uint256 amount)",
]);
const erc20 = parseAbi(["event Transfer(address indexed from, address indexed to, uint256 value)"]);
const log = (address, abi, eventName, args) => {
  const data = abi.find((e) => e.type === "event" && e.name === eventName).inputs.filter((i) => !i.indexed);
  return { address, topics: encodeEventTopics({ abi, eventName, args }), data: encodeAbiParameters(data, data.map((i) => args[i.name])) };
};
const transfer = (to, value, from = STORE, token = USDC) => log(token, erc20, "Transfer", { from, to, value });

const FIELDS = [["task", "bytes24"], ["paymentInfoHash", "bytes32"], ["accepted", "bool"], ["isFinal", "bool"], ["confidenceBps", "uint16"], ["decisionId", "uint256"], ["decisionLog", "address"]].map(([name, type]) => ({ name, type }));
const sign = (key, message, chainId) => {
  const inStages = message.stage !== undefined;
  const Decision = inStages ? [...FIELDS.slice(0, 2), { name: "stage", type: "uint8" }, ...FIELDS.slice(2)] : FIELDS;
  return key.signTypedData({ domain: { name: inStages ? "StagedCapture" : "JudgedCapture", version: "1", chainId, verifyingContract: CONTRACT }, types: { Decision }, primaryType: "Decision", message });
};

const BRIEF = "Count the words in the file.";
const LEVELS = ["Good", "Bad"];
const OPENING = "Work delivered outside BrainChain, sent in for a grade. Nobody was hired here; judge the result against the brief below.";
const taskOfTerms = (terms) => keccak256(toHex(canonicalStringify(terms))).slice(0, 50);
const TERMS = taskOfTerms({ brief: BRIEF, levels: LEVELS, pass: 0 });
const DESK_TASK = `0x${"d7".repeat(24)}`;

/** A decision as the brain records one: a paid grade, or a grade of `task` on the board. */
function graded(id, { accept = true, bps = 9000, brief = BRIEF, criteria = ["Bad", "Good"], passFrom = 1, set = active, task, kind = 2 } = {}) {
  const paid = accept ? bps / 10_000 : 1 - bps / 10_000;
  const grade = BigInt(keccak256(toHex(id)));
  const record = {
    kind: "grade",
    subject: (task ?? grade).toString(),
    request: { state: canonicalStringify({ task: { brief: `${OPENING}\n\n${brief}` }, result: "Twelve." }), questions: { decision: { type: "score", instructions: "i", criteria } } },
    model: "jev",
    answer: accept ? "accept" : "reject",
    confidence: bps / 10_000,
    jevPaid: paid,
    passFrom,
    probabilities: Object.fromEntries(criteria.map((_, i) => [i, i === passFrom ? paid : i === 0 ? 1 - paid : 0])),
  };
  const entry = {
    kind,
    subject: keccak256(encodeAbiParameters([{ type: "string" }, { type: "bytes32" }], ["x402-grade", toHex(grade, { size: 32 })])),
    inputHash: keccak256(toBytes(canonicalStringify(record.request))),
    answer: accept ? YES : NO,
    confidenceBps: bps,
    recordedAt: BigInt(CLOSES) - 7200n,
  };
  return { id, set, accept, bps, entry, body: JSON.stringify(record) };
}

/** `board` lists what the board applied to TASK, as [event, decision id, args]. */
function brainchain(decisions, { board = [], named = brain.address, from = 1000n } = {}) {
  const find = (address, id) => decisions.find((d) => d.set.log === address && d.id === id);
  const client = {
    transport: { url: "http://127.0.0.1:1" },
    getBlock: async () => ({ timestamp: from }),
    getTransaction: async () => ({ from: named }),
    readContract: async ({ functionName, address, args }) => {
      if (functionName === "count") return decisions.filter((d) => d.set.log === address).reduce((most, d) => (d.id > most ? d.id : most), 0n);
      if (functionName === "get" && [active.log, retired.log].includes(address)) return find(address, args[0]).entry;
      if (functionName === "brain") return named;
      throw new Error(`unexpected read ${functionName}`);
    },
    getContractEvents: async ({ eventName, address, args }) => {
      if (eventName === "BrainSet") return [{ args: { brain: named }, blockNumber: 1n, logIndex: 0 }];
      if (eventName === "Recorded") {
        const d = find(address, args.id);
        return [{ args: { id: d.id, ...d.entry, payloadHash: keccak256(toBytes(d.body)), payloadURI: `data:application/json;base64,${Buffer.from(d.body).toString("base64")}` }, blockNumber: 900n, transactionHash: TX }];
      }
      return (address === active.board ? board : [])
        .filter(([name, id]) => name === eventName && (args.decisionId === undefined || id === args.decisionId) && (args.id === undefined || args.id === TASK))
        .map(([, decisionId, more]) => ({ args: { id: TASK, decisionId, ...more } }));
    },
  };
  return { client, network, set: active, briefs: new Map(), offline: true };
}

const STAGES = [2_000_000n, 3_000_000n, 5_000_000n].map((amount, i) => ({ task: `0x${`e${i}`.repeat(24)}`, windowsClose: CLOSES, amount }));
const planSalt = (barBps, stages) =>
  BigInt(keccak256(encodeAbiParameters([{ type: "uint16" }, { type: "tuple[]", components: [{ name: "task", type: "bytes24" }, { name: "windowsClose", type: "uint48" }, { name: "amount", type: "uint120" }] }], [barBps, stages])));

/** A transaction that settled a payment on `d`, as the contracts leave it. The overrides break one thing at a time. */
async function settling(d, { stage, rest, task = TERMS, bar = 8000, fee = 100, says = {}, event: claims = {}, moves, info: change = {}, key = brain, bound = key.address, chainId = 8453, logs = (all) => all, wrap = (data) => data, plan = STAGES, captured = 0n, settled = 1n, status = "success" } = {}) {
  const inStages = stage !== undefined;
  const total = inStages ? 10_000_000n : PRICE;
  const amount = inStages ? STAGES[stage].amount : PRICE;
  const named = inStages ? STAGES[stage].task : task;
  const info = {
    operator: CONTRACT, payer: PAYER, receiver: SELLER, token: USDC, maxAmount: total, preApprovalExpiry: CLOSES - 9000, authorizationExpiry: CLOSES + 86_400, refundExpiry: CLOSES + 86_400,
    minFeeBps: fee, maxFeeBps: fee, feeReceiver: fee ? TREASURY : zeroAddress, salt: inStages ? planSalt(bar, STAGES) : BigInt(concat([task, toHex(bar, { size: 2 }), toHex(CLOSES, { size: 6 })])), ...change,
  };
  const id = paymentId(info, chainId);
  const signed = { task: named, paymentInfoHash: id, ...(inStages ? { stage } : {}), accepted: d.accept, isFinal: true, confidenceBps: d.bps, decisionId: d.id, decisionLog: d.set.log, ...says };
  const pays = moves ?? (signed.accepted && signed.confidenceBps >= bar);
  const cut = (amount * BigInt(fee)) / 10_000n;
  const event = { ...signed, amount, fee: cut, ...claims };
  const back = rest ?? total;
  const all = [
    ...(pays
      ? [transfer(TREASURY, cut), transfer(SELLER, amount - cut), log(ESCROW, escrow, "PaymentCaptured", { paymentInfoHash: id, amount, feeAmount: cut, feeReceiver: info.feeReceiver }), log(CONTRACT, inStages ? staged : judged, "Captured", event)]
      : [log(CONTRACT, inStages ? staged : judged, inStages ? "Refused" : "Voided", event)]),
    ...(inStages ? rest !== undefined : !pays) ? [transfer(PAYER, back), log(ESCROW, escrow, "PaymentVoided", { paymentInfoHash: id, amount: back })] : [],
    ...(inStages && rest !== undefined ? [log(CONTRACT, staged, "Voided", { paymentInfoHash: id, amount: back })] : []),
  ];
  const input = wrap(encodeFunctionData({ abi: inStages ? staged : judged, functionName: pays ? "capture" : inStages ? "refuse" : "void", args: [info, signed, await sign(key, signed, chainId)] }));
  return {
    getTransactionReceipt: async ({ hash }) => ({ status, blockNumber: 50n, transactionHash: hash, logs: logs(all, id) }),
    getTransaction: async () => ({ input }),
    getBlock: async () => ({ timestamp: BigInt(CLOSES) }),
    readContract: async ({ functionName, address, args }) => {
      if (functionName === "getTokenStore") assert.deepEqual([address, args], [ESCROW, [CONTRACT]]);
      return { brainOf: bound, getTokenStore: STORE, planOf: [bar, plan], settled, paymentState: [true, 0n, captured], symbol: "USDC", decimals: 6 }[functionName];
    },
  };
}
const absent = { getTransactionReceipt: async ({ hash }) => { throw new TransactionReceiptNotFoundError({ hash }); } };
const chains = (base, robinhood = absent, contracts = []) => [{ name: "Base", chainId: 8453, client: base, contracts }, { name: "Robinhood Chain", chainId: 4663, client: robinhood, contracts }];

const statusOf = (report) => Object.fromEntries(report.checks.map((c) => [c.name, c.status]));
const line = (checks, name) => checks.find((c) => c.name === name)?.message;
const failing = (report) => [...report.checks, ...report.decisions.flatMap((d) => d.checks)].filter((c) => c.status === "fail" || c.status === "error").map((c) => c.name);
const run = async (d, options = {}, chain) => verifyPayment(brainchain([d], chain), chains(await settling(d, options)), TX, CONTRACT);
const onBoard = (id, accepted, ...more) => ({ board: [["WorkGraded", id, { accepted }], [accepted ? "BountyPaid" : "BountyRefunded", undefined, {}], ...more] });
/** A board decision's own checks read the board and a brief these tests do not model, so only the payment's are looked at. */
const about = (report) => report.checks.filter((c) => c.status === "fail" || c.status === "error").map((c) => c.name);

describe("an escrowed payment checked against the decision it moved on", () => {
  it("passes one captured for a seller's accepted work, less the fee its payer signed", async () => {
    const report = await run(graded(41n));
    assert.deepEqual(failing(report), []);
    assert.deepEqual(statusOf(report), { contract: "skip", payment: "ok", signer: "ok", decision: "ok", outcome: "ok", paid: "ok" });
    assert.equal(line(report.checks, "paid"), "paid: 0.99 USDC went to 0x0000…00b2 and the 0.01 USDC fee the payer signed to 0x0000…00f3");
    assert.match(line(report.checks, "payment"), /: 1 USDC from 0x0000…00C1, held for 0x0000…00b2's work at a bar of 80%, all signed by the payer$/);
    assert.match(line(report.decisions[0].checks, "payment-terms"), /hash to the task the buyer signed for$/);
    assert.equal(line(report.decisions[0].checks, "threshold"), undefined);
    const { id, ...payment } = report.payment;
    assert.match(id, /^0x[0-9a-f]{64}$/);
    assert.deepEqual(payment, { chain: "Base", chainId: 8453, contract: CONTRACT, settledIn: TX, outcome: "captured", payer: PAYER, receiver: SELLER, amount: "1000000", token: USDC, symbol: "USDC", decimals: 6 });
  });

  it("passes one returned in full on a reject, and on an accept under the payer's bar", async () => {
    for (const d of [graded(41n, { accept: false }), graded(41n, { bps: 7900 })]) {
      const report = await run(d);
      assert.deepEqual(failing(report), []);
      assert.equal(report.payment.outcome, "returned");
      assert.equal(line(report.checks, "paid"), "paid: all 1 USDC went back to the payer, 0x0000…00C1");
    }
  });

  it("finds it on Robinhood Chain, with no fee, and says a listed contract is BrainChain's", async () => {
    const d = graded(41n);
    const report = await verifyPayment(brainchain([d]), chains(absent, await settling(d, { chainId: 4663, fee: 0 }), [CONTRACT]), TX);
    assert.deepEqual([failing(report), report.payment.chain, statusOf(report).contract, outcomeOf([report])], [[], "Robinhood Chain", "ok", "match"]);
    assert.equal(line(report.checks, "paid"), "paid: 1 USDC went to 0x0000…00b2");
  });

  it("reads a decision submitted through another contract", async () => {
    const report = await run(graded(41n), { wrap: (data) => concat(["0xdeadbeef", pad("0x20"), data, pad("0x")]) });
    assert.deepEqual(failing(report), []);
    const hidden = await run(graded(41n), { wrap: () => "0xdeadbeef" });
    assert.deepEqual([about(hidden), outcomeOf([hidden])], [["payment"], "unverified"]);
  });

  it("passes over another payment's call, or another decision, in the same calldata", async () => {
    const d = graded(41n);
    for (const decoy of [{ info: { receiver: STRANGER } }, { says: { decisionId: 40n, accepted: false }, moves: true }]) {
      const { input } = await (await settling(d, decoy)).getTransaction();
      assert.deepEqual(failing(await run(d, { wrap: (data) => concat(["0xdeadbeef", input, data]) })), []);
    }
  });

  it("holds a task's payment to what the board did, on the decision the task stands on", async () => {
    const yes = graded(41n, { task: TASK });
    const paid = await run(yes, { task: DESK_TASK }, onBoard(41n, true));
    assert.deepEqual(about(paid), []);
    assert.equal(line(paid.checks, "task"), "task: the board paid the worker for task 12 on decision 41, the last one it applied with confidence");
    assert.deepEqual(about(await run(graded(41n, { accept: false, task: TASK }), { task: DESK_TASK }, onBoard(41n, false))), []);
    // The poster's own bar was above the payment's.
    assert.deepEqual(about(await run(yes, { task: DESK_TASK, says: { accepted: false } }, onBoard(41n, false))), []);
    // A ruling without confidence leaves the grade standing, and one with it does not.
    const later = (confident) => ({ board: [["WorkGraded", 41n, { accepted: true }], ["Ruled", 42n, { confident }], ["BountyPaid", undefined, {}]] });
    assert.deepEqual(about(await run(yes, { task: DESK_TASK }, later(false))), []);
    assert.deepEqual(about(await run(yes, { task: DESK_TASK }, later(true))), ["task"]);
    assert.deepEqual(about(await run(yes, { task: DESK_TASK }, onBoard(41n, false))), ["task"]);
    assert.deepEqual(about(await run(yes, { task: DESK_TASK }, { board: [["WorkGraded", 41n, { accepted: true }]] })), ["task"]);
  });

  it("takes a return that names no decision only when it claims none", async () => {
    const none = { ...graded(0n, { accept: false, bps: 0 }) };
    const report = await run(none, { task: DESK_TASK });
    assert.deepEqual([failing(report), report.decisions.length], [[], 0]);
    assert.match(line(report.checks, "decision"), /ended before it was graded/);
    assert.deepEqual(about(await run(none, { task: DESK_TASK, says: { accepted: true, confidenceBps: 9000 } })), ["decision"]);
    assert.deepEqual(about(await run(none, { task: DESK_TASK, says: { confidenceBps: 9000 } })), ["decision"]);
    assert.deepEqual(about(await run(none, { task: DESK_TASK, says: { accepted: true } })), ["decision"]);
  });

  it("fails a decision signed otherwise than BrainChain recorded it", async () => {
    const d = graded(41n);
    for (const says of [{ confidenceBps: 9999 }, { accepted: false }, { decisionId: 42n }, { isFinal: false }]) assert.deepEqual(about(await run(d, { says })), ["decision"], Object.keys(says)[0]);
    assert.deepEqual(about(await run(graded(41n, { accept: false }), { says: { accepted: true } })), ["decision"]);
    assert.deepEqual(about(await run(graded(41n, { kind: 1 }))), ["decision"]);
    assert.deepEqual(about(await run(d, { says: { decisionLog: STRANGER } })), ["decision"]);
    assert.deepEqual(about(await run(d, { event: { decisionLog: STRANGER } })), ["decision"]);
    assert.deepEqual(about(await run(graded(41n, { bps: 7900 }), { says: { accepted: false } })), []);
  });

  it("reads the decision from the set its payment names, where the active set holds the same id", async () => {
    const old = graded(41n, { set: retired });
    const report = await verifyPayment(brainchain([graded(41n, { bps: 9500 }), old]), chains(await settling(old)), TX, CONTRACT);
    assert.deepEqual([failing(report), report.decisions[0].set], [[], "v3-6"]);
  });

  it("fails a payment moved to the other side than its decision", async () => {
    assert.deepEqual(about(await run(graded(41n, { accept: false }), { moves: true })), ["outcome"]);
    assert.deepEqual(about(await run(graded(41n, { bps: 7900 }), { moves: true })), ["outcome"]);
    assert.deepEqual(about(await run(graded(41n), { moves: false })), ["outcome"]);
  });

  it("fails a key the payment is not bound to, and one BrainChain never named or named only later", async () => {
    const d = graded(41n);
    assert.deepEqual(about(await run(d, { key: other, bound: brain.address })), ["signer"]);
    assert.deepEqual(about(await run(d, { key: other, bound: brain.address }, { named: other.address })), ["signer"]);
    assert.deepEqual(about(await run(d, { key: other })), ["signer"]);
    assert.deepEqual(about(await run(d, {}, { from: BigInt(CLOSES) + 1n })), ["signer"]);
  });

  it("fails a grade of anything but what the buyer signed for", async () => {
    assert.deepEqual(failing(await run(graded(41n, { brief: "Count the lines." }))), ["payment-terms"]);
    assert.deepEqual(failing(await run(graded(41n), { task: taskOfTerms({ brief: BRIEF, levels: ["Great", "Bad"], pass: 0 }) })), ["payment-terms"]);
    const evaluation = graded(41n);
    evaluation.entry.subject = keccak256(encodeAbiParameters([{ type: "string" }, { type: "uint256" }, { type: "uint256" }], ["acp-evaluation", 8453n, BigInt(JSON.parse(evaluation.body).subject)]));
    assert.deepEqual(failing(await run(evaluation)), ["payment-terms"]);
  });

  it("takes a brief apart as the seller's terms had it", async () => {
    const checks = { language: "python", code: "assert result" };
    const schema = { type: "object", required: ["n"] };
    const fence = { checks: `\n\n\`\`\`python checks\n${checks.code}\n\`\`\``, schema: `\n\n\`\`\`json schema\n${JSON.stringify(schema, null, 2)}\n\`\`\`` };
    for (const [brief, terms] of [
      [`Title: Words\n\n${BRIEF}`, { title: "Words" }],
      [`Title: Words\n\n${BRIEF}`, { brief: `Title: Words\n\n${BRIEF}` }],
      [`${BRIEF}${fence.checks}`, { checks }],
      [`${BRIEF}${fence.schema}`, { schema }],
      [`${BRIEF}${fence.checks}`, { brief: `${BRIEF}${fence.checks}` }],
      [`Title: Words\n\n${BRIEF}${fence.schema}${fence.checks}`, { title: "Words", schema, checks }],
    ]) {
      const report = await run(graded(41n, { brief }), { task: taskOfTerms({ brief: BRIEF, levels: LEVELS, pass: 0, ...terms }) });
      assert.equal(report.decisions[0].checks.find((c) => c.name === "payment-terms").status, "ok", Object.keys(terms).join());
    }
  });

  it("reaches the task hashes BrainChain's own code gives a buyer to sign", async () => {
    const usual = ["Misses what the brief asks", "Does what the brief asks, with minor gaps", "Does everything the brief asks, correctly and completely"];
    const schema = JSON.stringify({ type: "object", required: ["n"], properties: { n: { type: "integer" } } }, null, 2);
    for (const [task, brief, criteria] of [
      ["0xb536829dd6010ebf6fb1f19e2412009a120d4318df78dc80", "Count the words in the file.", usual],
      ["0xf7e61b4b1203e6aca7bcc245390bd499ef3cfabc7c8b9581", `Title: Words\n\nCount the words.\n\nTitle: not one\n\n\`\`\`json schema\n${schema}\n\`\`\`\n\n\`\`\`python checks\nassert 'n' in RESULT\n\`\`\``, ["Bad", "Poor", "Good"]],
      ["0xa1a9ec02a57f83e3e5d47cc77c26db524adba3e387b1a953", "Title: Sum\n\nWrite sum(a, b).\n\n```javascript checks\nif (sum(1, 2) !== 3) throw new Error('no');\n```", usual],
    ]) {
      const terms = async (d) => (await run(d, { task })).decisions[0].checks.find((c) => c.name === "payment-terms").status;
      assert.equal(await terms(graded(41n, { brief, criteria })), "ok", brief);
      assert.equal(await terms(graded(41n, { brief, criteria, passFrom: 2 })), "fail", brief);
    }
  });

  it("fails money that went elsewhere, or not in full", async () => {
    const without = (topic) => (all) => all.filter((l) => l.topics[0] !== topic);
    const TRANSFER = transfer(PAYER, 1n).topics[0];
    const captures = encodeEventTopics({ abi: escrow, eventName: "PaymentCaptured" })[0];
    const voids = encodeEventTopics({ abi: escrow, eventName: "PaymentVoided" })[0];
    const swap = (...with_) => (all) => [...without(TRANSFER)(all), ...with_];
    const yes = graded(41n);
    for (const logs of [
      without(TRANSFER),
      without(captures),
      swap(transfer(SELLER, 990_000n)),
      swap(transfer(TREASURY, 10_000n)),
      swap(transfer(SELLER, 980_000n), transfer(TREASURY, 10_000n)),
      swap(transfer(STRANGER, 990_000n), transfer(TREASURY, 10_000n)),
      swap(transfer(SELLER, 990_000n, STRANGER), transfer(TREASURY, 10_000n)),
      swap(transfer(SELLER, 990_000n, STORE, STRANGER), transfer(TREASURY, 10_000n)),
      (all, id) => [...all, log(ESCROW, escrow, "PaymentVoided", { paymentInfoHash: id, amount: 1n }), transfer(PAYER, 1n)],
      (all, id) => [...without(captures)(all), log(ESCROW, escrow, "PaymentCaptured", { paymentInfoHash: id, amount: PRICE, feeAmount: 20_000n, feeReceiver: TREASURY })],
      (all, id) => [...without(captures)(all), log(ESCROW, escrow, "PaymentCaptured", { paymentInfoHash: id, amount: PRICE - 1n, feeAmount: 10_000n, feeReceiver: TREASURY })],
      (all, id) => [...without(captures)(all), log(STRANGER, escrow, "PaymentCaptured", { paymentInfoHash: id, amount: PRICE, feeAmount: 10_000n, feeReceiver: TREASURY })],
      (all) => [...without(captures)(all), log(ESCROW, escrow, "PaymentCaptured", { paymentInfoHash: TX, amount: PRICE, feeAmount: 10_000n, feeReceiver: TREASURY })],
    ]) assert.deepEqual(failing(await run(yes, { logs })), ["paid"], String(logs));
    const no = graded(41n, { accept: false });
    for (const logs of [
      without(TRANSFER),
      without(voids),
      swap(transfer(STRANGER, PRICE)),
      (all, id) => [...without(voids)(all), log(ESCROW, escrow, "PaymentVoided", { paymentInfoHash: id, amount: 5n }), transfer(PAYER, 5n)],
      (all, id) => [...all, log(ESCROW, escrow, "PaymentCaptured", { paymentInfoHash: id, amount: 1n, feeAmount: 0n, feeReceiver: TREASURY })],
    ]) assert.deepEqual(failing(await run(no, { logs })), ["paid"], String(logs));
  });

  it("follows a job in stages: a paid stage, a refused one that waits, and the last with the rest returned", async () => {
    const chain = (d) => onBoard(d.id, d.accept);
    const yes = graded(41n, { task: TASK });
    const no = graded(42n, { accept: false, task: TASK });
    const first = await run(yes, { stage: 0, captured: 2_000_000n }, chain(yes));
    assert.deepEqual(about(first), []);
    assert.deepEqual([first.payment.stage, first.payment.stages, first.payment.amount], [1, 3, "10000000"]);
    assert.match(line(first.checks, "payment"), /: stage 1 of 3, 2 USDC of 10 USDC from /);
    assert.equal(line(first.checks, "paid"), "paid: 1.98 USDC went to 0x0000…00b2 and the 0.02 USDC fee the payer signed to 0x0000…00f3, and 1 of 3 stages are decided now");
    const second = await run(no, { stage: 1, settled: 3n, captured: 2_000_000n }, chain(no));
    assert.deepEqual([about(second), second.payment.outcome], [[], "refused"]);
    assert.equal(line(second.checks, "paid"), "paid: nothing moved yet: the stage's 3 USDC goes back once every stage is decided, and 2 of 3 stages are decided now");
    const last = await run(yes, { stage: 2, settled: 7n, rest: 3_000_000n, captured: 7_000_000n }, chain(yes));
    assert.deepEqual(about(last), []);
    assert.match(line(last.checks, "paid"), /, and 3 USDC, all that was held for refused stages, went back to the payer, 0x0000…00C1$/);
    assert.deepEqual(about(await run(yes, { stage: 2, settled: 7n, rest: 2_000_000n, captured: 7_000_000n }, chain(yes))), ["paid"]);
    const astray = (all) => all.filter((l) => l.topics[2] !== transfer(PAYER, 1n).topics[2]);
    assert.deepEqual(about(await run(yes, { stage: 2, settled: 7n, rest: 3_000_000n, captured: 7_000_000n, logs: astray }, chain(yes))), ["paid"]);
    const taken = (all, id) => [...all, log(ESCROW, escrow, "PaymentCaptured", { paymentInfoHash: id, amount: 1n, feeAmount: 0n, feeReceiver: TREASURY })];
    assert.deepEqual(about(await run(no, { stage: 1, settled: 3n, logs: taken }, chain(no))), ["paid"]);
  });

  it("fails a stage under a plan its payer did not sign", async () => {
    const yes = graded(41n, { task: TASK });
    for (const plan of [STAGES.slice(0, 2), STAGES.map((s, i) => (i ? s : { ...s, amount: 1n })), []]) assert.deepEqual(about(await run(yes, { stage: 0, plan }, onBoard(41n, true))), ["payment"]);
  });

  it("fails a settlement of another task than the payer signed for, or under another contract", async () => {
    assert.deepEqual(about(await run(graded(41n), { says: { task: DESK_TASK } })), ["payment"]);
    assert.deepEqual(about(await run(graded(41n), { says: { task: DESK_TASK }, event: { task: TERMS } })), ["payment"]);
    assert.deepEqual(about(await run(graded(41n), { info: { operator: STRANGER } })), ["payment"]);
  });

  it("throws for a transaction it has nothing to check in", async () => {
    const d = graded(41n);
    const base = await settling(d);
    const of = (client, named = CONTRACT, robinhood) => verifyPayment(brainchain([d]), chains(client, robinhood), TX, named);
    await assert.rejects(of(absent), /^Error: No transaction 0x5e.* on Base or Robinhood Chain$/);
    await assert.rejects(of(absent, CONTRACT, { getTransactionReceipt: async () => { throw new Error("rpc down"); } }), /rpc down/);
    await assert.rejects(of(await settling(d, { status: "reverted" })), /reverted, so it moved no payment/);
    await assert.rejects(of(base, null), /lists no BrainChain escrow contract on Base\. Name the one .* with --contract/);
    await assert.rejects(of(base, STRANGER), /releases or returns no payment held under 0x4444/);
    await assert.rejects(of(await settling(d, { logs: (all) => [...all, all.at(-1)] })), /settles 2 payments or stages/);
    await assert.rejects(of(await settling(d, { logs: () => [log(ESCROW, escrow, "PaymentReclaimed", { paymentInfoHash: TX, amount: PRICE })] })), /took a payment back from the escrow after its deadline\. No decision moved it/);
  });
});

describe("--payment on the command line", () => {
  const cli = fileURLToPath(new URL("../dist/cli.js", import.meta.url));

  it("refuses a command line it cannot run", () => {
    for (const [args, message] of [
      [["testnet", "--payment", TX], /^BrainChain decides escrowed payments from mainnet only, so --payment reads mainnet\n$/],
      [["mainnet", "--payment", "41"], /^A transaction hash is 0x and 64 hex digits\n$/],
      [["mainnet", "--payment", TX, "--contract", "0x12"], /^--contract needs an address: 0x and 40 hex digits\n$/],
      [["mainnet", "--payment", TX, "--set", "v3-6"], /^--payment takes only --contract, --rpc, --base-rpc, --payment-rpc, --offline and --json, not --set/],
      [["mainnet", "--job", "1", "--contract", CONTRACT], /^--job takes only .* not --contract/],
      [["mainnet", "--payment", TX, "--job", "1"], /^Check one thing at a time/],
      [["desk-order", TX, "--payment", TX], /^desk-order takes only --quote, --rpc and --json, not --payment/],
    ]) {
      const { status, stderr } = spawnSync(process.execPath, [cli, ...args], { encoding: "utf8" });
      assert.equal(status, 2, args.join(" "));
      assert.match(stderr, message, args.join(" "));
    }
  });
});
