import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { readFileSync } from "node:fs";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, beforeEach, describe, it } from "node:test";
import { fileURLToPath } from "node:url";

import { decodeFunctionData, encodeAbiParameters, encodeEventTopics, encodeFunctionResult, keccak256, parseAbiParameters, toBytes, toHex } from "viem";

import { decisionLogAbi, taskBoardAbi } from "../dist/abi.js";
import { canonicalStringify } from "../dist/canonical.js";
import { NETWORKS } from "../dist/deployments.js";
import { differences, drawn, firstBlockAt, replaySample, summaryOf, weekOf } from "../scripts/replay-week.mjs";

const SECOND = "deepseek/deepseek-v4.1-flash-1017";
const utc = (seconds) => new Date(seconds * 1000).toISOString();

describe("the week", () => {
  it("runs from Monday to Monday in UTC", () => {
    const { from, to } = weekOf("2026-W51");
    assert.deepEqual([utc(from), utc(to)], ["2026-12-14T00:00:00.000Z", "2026-12-21T00:00:00.000Z"]);
    assert.equal(utc(weekOf("2027-W01").from), "2027-01-04T00:00:00.000Z");
    assert.equal(utc(weekOf("2025-W01").from), "2024-12-30T00:00:00.000Z");
  });

  it("is refused when the year has no such week", () => {
    assert.equal(utc(weekOf("2026-W53").from), "2026-12-28T00:00:00.000Z");
    for (const week of ["2025-W53", "2026-W00", "2026-W54", "2026-51", undefined]) assert.throws(() => weekOf(week), /week/);
  });

  it("starts at the first block of its first second, and has no end before a later block exists", async () => {
    const times = [10, 20, 20, 30, 45];
    const client = { getBlock: async ({ blockNumber = BigInt(times.length - 1) } = {}) => ({ number: blockNumber, timestamp: BigInt(times[Number(blockNumber)]) }) };
    const at = async (time) => (await firstBlockAt(client, time))?.number;
    assert.deepEqual(await Promise.all([0, 10, 11, 20, 21, 45, 46].map(at)), [0n, 0n, 1n, 1n, 3n, 4n, undefined]);
  });
});

describe("the draw", () => {
  const grades = Array.from({ length: 12 }, (_, i) => ({ set: "v3-6", id: i + 1 }));

  it("depends on the seed and the grades, not on the order they are read in", () => {
    const order = drawn("0xaa", grades);
    assert.deepEqual(drawn("0xaa", [...grades].reverse()), order);
    assert.notDeepEqual(drawn("0xab", grades), order);
    assert.deepEqual([...order].sort((a, b) => a.id - b.id), grades);
    // sha256 of "0xaa:v3-6:<id>", worked out with shasum.
    assert.deepEqual(order.slice(0, 3).map((g) => g.id), [4, 9, 8]);
  });

  it("tells grades of two contract sets with one id apart", () => {
    const two = [{ set: "v3-5", id: 1 }, { set: "v3-6", id: 1 }];
    const firsts = new Set(Array.from({ length: 20 }, (_, i) => drawn(`0x${i}`, two)[0].set));
    assert.equal(firsts.size, 2);
  });
});

const ACCEPTED = { outcome: "the work is accepted", confidence: 0.9, paying: 0.9 };
const REFUSED = { outcome: "the work is not accepted", confidence: 0.6, paying: 0.4 };
const report = (id, run = {}, fields = {}) => ({
  id,
  task: id + 100,
  verdict: "match",
  checks: [],
  request: { model: SECOND, requestHash: `sha256:${id}`, sentHash: `sha256:sent${id}` },
  recorded: { members: [{ role: "Jev", model: "jev-1.15.0" }, { role: "the second grader", model: SECOND }], decision: { ...ACCEPTED, answer: "accept" } },
  runs: [{ run: 1, status: "answered", ms: 5, probabilities: { 0: 0.1, 1: 0.9 }, paid: 0.9, decision: { ...ACCEPTED, answer: "accept", changed: false }, ...run }],
  ...fields,
});
const unanswered = (status) => ({ status, probabilities: undefined, paid: undefined, decision: undefined, error: "no answer" });
const walk = (reports, options = {}) =>
  replaySample({ grades: reports.map(({ id }) => ({ set: "v3-6", id })), size: 10, model: "open/model", replay: async ({ id }) => reports.find((r) => r.id === id), ...options });

describe("the sample", () => {
  it("replaces a grade that cannot be replayed, keeps its reason, and stops at its size", async () => {
    const asked = [];
    const reports = [report(1), { id: 2, checks: [], refused: "it is about a private task", runs: [] }, report(3), report(4)];
    const { sample, refused } = await walk(reports, { size: 2, replay: async ({ id }) => (asked.push(id), reports.find((r) => r.id === id)) });
    assert.deepEqual(sample.map((r) => r.id), [1, 3]);
    assert.deepEqual(refused, [{ set: "v3-6", id: 2, reason: "it is about a private task" }]);
    assert.deepEqual(asked, [1, 2, 3]);
  });

  it("keeps the place of a call that gave no answer, and leaves it out of the share", async () => {
    const reports = [report(1, unanswered("timed out")), report(2, unanswered("failed")), report(3, { ...unanswered("off-schema"), error: undefined, content: "no" }), report(4, { decision: { ...REFUSED, answer: "reject", changed: true } }), report(5), report(6, unanswered("failed"))];
    const drawnSample = await walk(reports);
    const summary = summaryOf(Array(9), drawnSample);
    assert.deepEqual(summary, { grades: 9, refused: 0, sampled: 6, answered: 2, offSchema: 1, failed: 2, timedOut: 1, compared: 2, changed: 1, acceptedToRefused: 1, changedShare: 0.5 });
    assert.equal(drawnSample.sample[2].content, "no");
    assert.deepEqual(drawnSample.sample[3].replayed, REFUSED);
  });

  it("counts a change towards acceptance apart from one towards refusal", async () => {
    const recorded = { ...report(1).recorded, decision: REFUSED };
    const summary = summaryOf([1], await walk([report(1, { decision: { ...ACCEPTED, changed: true } }, { recorded })]));
    assert.deepEqual([summary.changed, summary.acceptedToRefused], [1, 0]);
  });

  it("gives no share when nothing could be compared", async () => {
    const summary = summaryOf([1], await walk([report(1, unanswered("failed"))]));
    assert.deepEqual([summary.compared, summary.changedShare], [0, null]);
    const open = await walk([report(1, { decision: undefined })]);
    assert.deepEqual([summaryOf([1], open).answered, summaryOf([1], open).compared], [1, 0]);
  });

  it("stops when a record cannot be reached, instead of drawing another grade", async () => {
    const down = { id: 1, checks: [{ name: "fetch", status: "error", message: "could not fetch the record: 525" }], refused: "its record could not be read", runs: [] };
    await assert.rejects(walk([down, report(2)]), /^Error: decision 1 on set v3-6: could not fetch the record: 525$/);
  });

  it("stops when the model judged one of the grades, under any provider's name", async () => {
    for (const model of [SECOND, "deepseek-v4.1-flash-1017", "Other/DeepSeek-V4.1-flash-1017", "jev-1.15.0"]) await assert.rejects(walk([report(1)], { model }), /judged decision 1 on set v3-6/);
  });
});

describe("checking a file", () => {
  const worked = async (reports = [report(1), report(2, unanswered("failed")), report(3)]) => {
    const drawnSample = await walk(reports);
    return { seed: { chainId: 4663, block: 1, hash: "0xaa" }, summary: summaryOf(reports, drawnSample), ...drawnSample };
  };

  it("finds nothing wrong with the file it wrote", async () => {
    assert.deepEqual(differences(await worked(), await worked()), []);
  });

  it("names each thing that was altered", async () => {
    const altered = async (change) => {
      const file = await worked();
      change(file);
      return differences(file, await worked());
    };
    const cases = [
      [(f) => (f.seed.hash = "0xbb"), /^seed: /],
      [(f) => f.sample.reverse(), /^grades sampled: /],
      [(f) => f.sample.pop(), /^grades sampled: /],
      [(f) => f.refused.push({ set: "v3-6", id: 9, reason: "none" }), /^grades refused: /],
      [(f) => (f.sample[0].requestHash = "sha256:other"), /^decision 1, requestHash: /],
      [(f) => (f.sample[0].sentHash = "sha256:other"), /^decision 1, sentHash: /],
      [(f) => (f.sample[0].judge = "other"), /^decision 1, judge: /],
      [(f) => (f.sample[0].recorded.outcome = REFUSED.outcome), /^decision 1, recorded: /],
      [(f) => (f.sample[0].changed = true), /^decision 1, changed: /],
      [(f) => (f.sample[0].replayed.outcome = REFUSED.outcome), /^decision 1, replayed outcome: /],
      [(f) => (f.sample[0].status = "failed"), /^decision 1: failed, with an answer$/],
      [(f) => (f.sample[1].status = "answered"), /^decision 2: answered, without an answer$/],
      [(f) => (f.summary.changedShare = 0.9), /^summary: /],
      [(f) => (f.summary.grades = 50), /^summary: /],
    ];
    for (const [change, expected] of cases) assert.match((await altered(change))[0] ?? "nothing", expected);
  });
});

describe("the command", () => {
  const MAINNET = 274663;
  const ROBINHOOD = 4663;
  const { from, to } = weekOf("2026-W51");
  const KEY = "sk-test-0123456789abcdefghij";
  const script = fileURLToPath(new URL("../scripts/replay-week.mjs", import.meta.url));
  // Made by the brain's decideGrade, askOpinion and withEvidence.
  const { brief: BRIEFED, record: RECORD } = JSON.parse(readFileSync(new URL("./fixtures/panel/weighted-grade.json", import.meta.url), "utf8"));
  const body = JSON.stringify(RECORD);
  const brief = JSON.stringify(BRIEFED);
  const active = NETWORKS.mainnet.sets[0];
  const YES = toHex(1n, { size: 32 });
  const STRANGER = "0x00000000000000000000000000000000000000aa";
  const HASH = `0x${"ab".repeat(32)}`;
  const asked = [];
  let server;
  let base;
  let dir;
  let answers;

  const { image, app, brain } = RECORD.versions;
  const subject = keccak256(encodeAbiParameters(parseAbiParameters("uint256, address, uint256"), [BigInt(MAINNET), active.board, 7n]));
  const inputHash = keccak256(toBytes(canonicalStringify(RECORD.request)));
  const decision = { kind: 2, subject, inputHash, answer: YES, confidenceBps: 8375, recordedAt: BigInt(from + 60) };
  const task = { poster: STRANGER, bounty: 1n, deadline: 0n, status: 4, accepted: true, disputed: false, disputedByModel: false, model: HASH, briefHash: keccak256(toBytes(brief)), resultHash: HASH, submittedAt: 0n, gradedAt: 0n, disputedAt: 0n, postedAt: 0n, payee: STRANGER, feeRecipient: STRANGER, feeBps: 0, hireThresholdBps: 5000, gradeThresholdBps: 8000, ruleThresholdBps: 8000, gradeWindow: 0n, disputeWindow: 0n, ruleWindow: 0n };
  // Blocks 0 to 4: before the week, its first second, inside it twice, and the first of the next.
  const TIMES = [from - 1, from, from + 60, to - 1, to];

  const logsOf = () => {
    const log = (address, topics, data, block) => ({ address, topics, data, blockNumber: toHex(block), blockHash: HASH, transactionHash: HASH, transactionIndex: "0x0", logIndex: "0x0", removed: false });
    const graded = (id, block) => log(active.board, encodeEventTopics({ abi: taskBoardAbi, eventName: "WorkGraded", args: { id: 7n, decisionId: id } }), encodeAbiParameters([{ type: "bool" }], [true]), block);
    return [
      log(active.log, encodeEventTopics({ abi: decisionLogAbi, eventName: "Recorded", args: { id: 1n, kind: 2, subject } }), encodeAbiParameters(parseAbiParameters("bytes32, bytes32, uint16, bytes32, string"), [inputHash, YES, 8375, keccak256(toBytes(body)), `${base}/record.json#evidence=${RECORD.evidence}`]), 2),
      log(active.log, encodeEventTopics({ abi: decisionLogAbi, eventName: "BrainSet", args: { brain } }), "0x", 0),
      log(active.log, encodeEventTopics({ abi: decisionLogAbi, eventName: "BrainAttested", args: { brain, image, app } }), "0x", 0),
      log(active.board, encodeEventTopics({ abi: taskBoardAbi, eventName: "Posted", args: { id: 7n, poster: STRANGER } }), encodeAbiParameters(parseAbiParameters("uint128, uint64, bytes32, string"), [1n, 0n, keccak256(toBytes(brief)), `data:application/json;base64,${Buffer.from(brief).toString("base64")}`]), 1),
      graded(99n, 0),
      graded(1n, 2),
      graded(98n, 4),
    ];
  };

  const rpc = (chainId, { method, params: [params, ...rest] = [] }) => {
    if (method === "eth_chainId") return toHex(chainId);
    if (method === "eth_getBlockByNumber") {
      const number = params === "latest" ? TIMES.length - 1 : Number(params);
      return { number: toHex(number), hash: HASH, timestamp: toHex(TIMES[number]), transactions: [] };
    }
    if (method === "eth_getLogs") {
      const [low, high] = [params.fromBlock, params.toBlock].map((b) => (b === undefined || b === "latest" ? Infinity : Number(b)));
      return logsOf().filter((l) => l.topics[0] === params.topics[0] && l.address.toLowerCase() === params.address.toLowerCase() && (low > 4 || Number(l.blockNumber) >= low) && Number(l.blockNumber) <= high);
    }
    if (method === "eth_getTransactionByHash") return { hash: params, from: brain, to: active.log, blockHash: HASH, blockNumber: "0x2", transactionIndex: "0x0", nonce: "0x0", gas: "0x0", gasPrice: "0x0", value: "0x0", input: "0x", type: "0x0", v: "0x1b", r: "0x1", s: "0x1" };
    assert.equal(method, "eth_call", `${method} ${rest}`);
    const board = params.to.toLowerCase() === active.board.toLowerCase();
    const abi = board ? taskBoardAbi : decisionLogAbi;
    const { functionName } = decodeFunctionData({ abi, data: params.data });
    return encodeFunctionResult({ abi, functionName, result: { count: board ? 7n : 1n, get: board ? task : decision, brain }[functionName] });
  };

  before(async () => {
    dir = await mkdtemp(join(tmpdir(), "replay-week-"));
    server = createServer((request, response) => {
      let text = "";
      request.on("data", (chunk) => (text += chunk));
      request.on("end", () => {
        const send = (value, status = 200) => response.writeHead(status, { "content-type": "application/json" }).end(typeof value === "string" ? value : JSON.stringify(value));
        if (request.url === "/record.json") return send(body);
        if (request.url === "/v1/chat/completions") {
          asked.push({ authorization: request.headers.authorization, model: JSON.parse(text).model });
          const answer = answers.shift();
          if (answer === "hang") return;
          return typeof answer === "number" ? send({ error: "no" }, answer) : send({ choices: [{ message: { content: JSON.stringify({ probabilities: answer }) } }] });
        }
        const call = JSON.parse(text);
        try {
          send({ jsonrpc: "2.0", id: call.id, result: rpc(request.url === "/parent" ? ROBINHOOD : MAINNET, call) });
        } catch (error) {
          send({ jsonrpc: "2.0", id: call.id, error: { code: -32000, message: `${call.method}: ${error.message}` } });
        }
      });
    });
    await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
    base = `http://127.0.0.1:${server.address().port}`;
  });
  after(async () => {
    server.closeAllConnections();
    server.close();
    await rm(dir, { recursive: true });
  });
  beforeEach(() => {
    asked.length = 0;
    answers = [];
  });

  const run = (args, env = {}) =>
    new Promise((resolve) => {
      const child = spawn(process.execPath, [script, ...args], { env: { ...process.env, ...env } });
      const out = { stdout: "", stderr: "" };
      for (const name of ["stdout", "stderr"]) child[name].on("data", (chunk) => (out[name] += chunk));
      child.on("close", (code) => resolve({ code, ...out }));
    });
  const chains = () => ["--rpc", `${base}/rpc`, "--parent-rpc", `${base}/parent`];
  const ask = (...more) => ["--week", "2026-W51", "--model", "open/model", "--weights", "rev 1", "--base-url", `${base}/v1`, ...chains(), ...more];

  it("replays the week's one grade, writes the file, and checks it without asking the model", async () => {
    answers = [{ 0: 0.9, 1: 0.05, 2: 0.05 }];
    const path = join(dir, "week.json");
    const ran = await run(ask("--out", path, "--api-key-env", "WEEK_KEY"), { WEEK_KEY: KEY });
    assert.equal(ran.code, 0, ran.stderr);
    assert.deepEqual(asked, [{ authorization: `Bearer ${KEY}`, model: "open/model" }]);
    const written = await readFile(path, "utf8");
    assert.doesNotMatch(written + ran.stdout + ran.stderr, new RegExp(KEY));
    const file = JSON.parse(written);
    assert.deepEqual(file.seed, { chainId: ROBINHOOD, block: 4, hash: HASH });
    assert.deepEqual(file.summary, { grades: 1, refused: 0, sampled: 1, answered: 1, offSchema: 0, failed: 0, timedOut: 0, compared: 1, changed: 1, acceptedToRefused: 1, changedShare: 1 });
    const [row] = file.sample;
    assert.deepEqual([row.set, row.id, row.task, row.judge, row.requestHash], [active.key, 1, 7, SECOND, RECORD.second.requestHash]);
    assert.deepEqual([row.recorded.outcome, row.replayed.outcome], ["the work is accepted", "the work is not accepted"]);

    const checked = await run(["--check", path, ...chains()]);
    assert.equal(checked.code, 0, checked.stdout + checked.stderr);
    assert.match(checked.stdout, /^2026-W51: the seed, the 1 grades drawn, the 0 refused and every outcome work out as the file says\.\n$/);
    assert.equal(asked.length, 1);

    await writeFile(path, JSON.stringify({ ...file, sample: [{ ...row, probabilities: { 0: 0, 1: 0.5, 2: 0.5 } }] }));
    const forged = await run(["--check", path, ...chains()]);
    assert.equal(forged.code, 1, forged.stderr);
    assert.match(forged.stdout, /^decision 1, changed: the file says true, and it works out as false\n/);

    // The sample's size comes from the file, so a file cannot be checked at another one.
    await writeFile(path, JSON.stringify({ ...file, size: 101 }));
    assert.equal((await run(["--check", path, ...chains()])).code, 2);
  });

  it("exits 1 when no answer could be compared, and still writes what happened", async () => {
    answers = [500];
    const ran = await run(ask());
    assert.equal(ran.code, 1, ran.stderr);
    const file = JSON.parse(ran.stdout);
    assert.deepEqual([file.summary.failed, file.summary.changedShare, file.sample[0].status], [1, null, "failed"]);
  });

  it("gives each answer the time --timeout allows", async () => {
    answers = ["hang"];
    const ran = await run(ask("--timeout", "1"));
    assert.equal(ran.code, 1, ran.stderr);
    const file = JSON.parse(ran.stdout);
    assert.deepEqual([file.timeoutMs, file.summary.timedOut, file.sample[0].error], [1000, 1, "no answer within 1 s"]);
  });

  it("checks its arguments before it asks anything", async () => {
    const cases = [
      [["--week", "2026-W51"], /^--model is needed\n/],
      [["--week", "2026-W51", "--model", "m", "--base-url", "https://api.example.com/v1"], /^--weights is needed\n/],
      [ask("--week", "2026-W60"), /^2026 has no week 60\n/],
      [ask("--week", "2026-W52"), /^2026-W52 is not over yet\n/],
      [ask("--sample", "0"), /^--sample is a whole number from 1 to 100\n/],
      [ask("--timeout", "601"), /^--timeout is a whole number from 1 to 600\n/],
      [ask("--network", "toString"), /^--network is mainnet or testnet\n/],
      [ask("--base-url", "ftp://x"), /^--base-url needs an http or https URL\n/],
      [ask("--api-key-env", "NO_SUCH_KEY_SET"), /^The variable --api-key-env names is not set\n/],
      [ask("--api-key-env", "WEEK_KEY", "--base-url", "http://api.example.com/v1"), /^--base-url is plain http/],
      [ask("--parent-rpc", `${base}/rpc`), /^That RPC does not serve Robinhood Chain\n/],
      [["--check", "x.json", "--model", "m"], /^--model does not go with --check/],
      [["--nope"], /Unknown option '--nope'/],
    ];
    const results = await Promise.all(cases.map(([args]) => run(args, { WEEK_KEY: KEY })));
    results.forEach(({ code, stderr }, i) => {
      assert.equal(code, 2, stderr);
      assert.match(stderr, cases[i][1]);
    });
    assert.deepEqual(asked, []);
  });
});
