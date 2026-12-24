import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { createServer } from "node:http";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { blockBefore, client, compare, findings, logs, parse, readEvents, RpcError, summarize } from "../validators.mjs";

const TOOL = fileURLToPath(new URL("../validators.mjs", import.meta.url));
const CREATED = "0x901c3aee23cf4478825462caaab375c606ab83516060388344f0650340753630";
const CONFIRMED = "0xfc42829b29c259a7370ab56c8f69fce23b5f351a9ce151da453281993ec0090c";
const OURS = `0x${"a1".repeat(20)}`;
const THEIRS = `0x${"b2".repeat(20)}`;
const DAY = 86_400;
const NOW = 1_798_000_000;
const HEAD = 200_000_000;
const PACE = 10;

const hex = (n) => `0x${n.toString(16)}`;
const word = (n) => BigInt(n).toString(16).padStart(64, "0");
const hash = (n) => `0x${word(n)}`;
const numberAt = (time) => HEAD - (NOW - time) * PACE;
const timeAt = (number) => NOW - Math.floor((HEAD - number) / PACE);

function created(id, parent, by, time) {
  const words = Array.from({ length: 25 }, () => word(0));
  words[13] = word(1000 + id);
  words[14] = word(2000 + id);
  return { topics: [CREATED, hash(id), hash(parent)], data: `0x${words.join("")}`, by, time };
}
const confirmed = (id, by, time) => ({ topics: [CONFIRMED, hash(id)], data: `0x${word(0)}${word(0)}`, by, time });

/** A parent chain holding these events, ten blocks a second, that refuses wide log queries when told to. */
function chain(events, { allowed = [OURS], open = false, paused = false, widest = Infinity, chainId = 4663 } = {}) {
  const raw = events.map((event, i) => ({ ...event, blockNumber: hex(numberAt(event.time)), transactionHash: hash(9000 + i), blockTimestamp: "0x0" }));
  const answers = {
    eth_chainId: () => hex(chainId),
    eth_getBlockByNumber: ([tag]) => {
      const number = tag === "latest" ? HEAD : Number(tag);
      const transactions = raw.filter((log) => Number(log.blockNumber) === number).map((log) => ({ hash: log.transactionHash, from: log.by }));
      return { number: hex(number), timestamp: hex(timeAt(number)), transactions };
    },
    eth_getLogs: ([{ topics: [topic], fromBlock, toBlock }]) => {
      if (Number(toBlock) - Number(fromBlock) + 1 > widest) throw new RpcError("range too large");
      return raw.filter((log) => log.topics[0] === topic && Number(log.blockNumber) >= Number(fromBlock) && Number(log.blockNumber) <= Number(toBlock));
    },
    eth_call: ([{ data }]) =>
      ({
        "0xb7ab4db5": `0x${word(32)}${word(allowed.length)}${allowed.map((a) => a.slice(2).padStart(64, "0")).join("")}`,
        "0x12ab3d3b": hash(open ? 1 : 0),
        "0x5c975abb": hash(paused ? 1 : 0),
        "0x6177fd18": hash(data.endsWith(OURS.slice(2)) ? 1 : 0),
        "0xef40a670": hash(10n ** 16n),
      })[data.slice(0, 10)],
  };
  return answers;
}

const node = (known, syncing = false) => ({
  eth_syncing: () => syncing,
  eth_getBlockByHash: ([blockHash]) => {
    const id = Number(BigInt(blockHash)) - 1000;
    return Object.hasOwn(known, id) ? { extraData: hash(known[id]) } : null;
  },
});

const both = async (parent, from) => [...(await logs(parent, OURS, CREATED, from, HEAD)), ...(await logs(parent, OURS, CONFIRMED, from, HEAD))];

const direct = (answers) => ({
  rpc: async (method, params = []) => answers[method](params),
  batch: async (calls) => calls.map(([method, params]) => answers[method](params)),
});

async function serve(t, answers, { refuse = 0 } = {}) {
  let refused = 0;
  const one = ({ id, method, params }) => {
    try {
      return { jsonrpc: "2.0", id, result: answers[method](params) };
    } catch (error) {
      return { jsonrpc: "2.0", id, error: { message: error.message } };
    }
  };
  const server = createServer(async (request, response) => {
    let body = "";
    for await (const chunk of request) body += chunk;
    if (refused < refuse) {
      refused++;
      response.writeHead(429).end();
      return;
    }
    const payload = JSON.parse(body);
    // Answers to a batch may come in any order.
    response.end(JSON.stringify(Array.isArray(payload) ? payload.map(one).reverse() : one(payload)));
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  t.after(() => server.close());
  return `http://127.0.0.1:${server.address().port}`;
}

function run(...args) {
  return new Promise((resolve) => {
    const child = spawn(process.execPath, [TOOL, ...args]);
    let [out, err] = ["", ""];
    child.stdout.on("data", (chunk) => (out += chunk));
    child.stderr.on("data", (chunk) => (err += chunk));
    child.on("close", (code) => resolve({ code, out, err }));
  });
}

const week = [
  created(1, 0, OURS, NOW - 3 * DAY),
  confirmed(1, THEIRS, NOW - 3 * DAY + 60),
  created(2, 1, OURS, NOW - 2 * DAY),
  confirmed(2, THEIRS, NOW - 2 * DAY + 60),
  created(3, 2, OURS, NOW - DAY),
];

test("counts what each sender posted and confirmed, by day", async () => {
  const parent = direct(chain(week));
  const events = await readEvents(parent, await both(parent, numberAt(NOW - 7 * DAY)));
  const { validators, days, rivals } = summarize(events);
  assert.deepEqual([validators.get(OURS).posted, validators.get(OURS).confirmed, validators.get(OURS).days.size], [3, 0, 3]);
  assert.deepEqual([validators.get(THEIRS).posted, validators.get(THEIRS).confirmed, validators.get(THEIRS).days.size], [0, 2, 2]);
  assert.equal(validators.get(OURS).last, NOW - DAY);
  assert.equal(days.size, 3);
  assert.deepEqual(rivals, []);
  assert.deepEqual([events[0].blockHash, events[0].sendRoot, events[0].parent], [hash(1001), hash(2001), hash(0)]);
});

test("two assertions on one parent are rivals, one seen twice is not", () => {
  const at = (assertion, parent) => ({ kind: "posted", by: OURS, time: NOW, assertion, parent });
  assert.deepEqual(summarize([at("0x1", "0x0"), at("0x2", "0x0")]).rivals, [{ parent: "0x0", assertions: ["0x1", "0x2"] }]);
  assert.deepEqual(summarize([at("0x1", "0x0"), at("0x1", "0x0"), at("0x2", "0x1")]).rivals, []);
});

test("a refused log range is split until it is taken, and no log is lost or read twice", async () => {
  const answers = chain(week, { widest: 700_000 });
  let queries = 0;
  const counted = { ...answers, eth_getLogs: (params) => (queries++, answers.eth_getLogs(params)) };
  const found = await logs(direct(counted), OURS, CREATED, numberAt(NOW - 7 * DAY), HEAD);
  assert.deepEqual(found.map((log) => log.topics[1]), [1, 2, 3].map(hash));
  assert.ok(queries < 40, `${queries} queries`);
});

test("pages meet without a gap or an overlap, and grow back after one refusal", async () => {
  const asked = [];
  const parent = {
    rpc: async (method, [{ fromBlock, toBlock }]) => {
      const [from, to] = [Number(fromBlock), Number(toBlock)];
      if (asked.length === 0 && to - from > 1_000_000) throw new RpcError("range too large");
      asked.push([from, to]);
      return [];
    },
  };
  await logs(parent, OURS, CREATED, 1, HEAD);
  assert.equal(asked[0][0], 1);
  assert.equal(asked.at(-1)[1], HEAD);
  for (let i = 1; i < asked.length; i++) assert.equal(asked[i][0], asked[i - 1][1] + 1);
  assert.ok(asked.length < 30, `${asked.length} pages`);
});

test("the window starts at or before the time asked for, and never before the rollup", async () => {
  const answers = chain([]);
  const head = answers.eth_getBlockByNumber(["latest"]);
  const wanted = NOW - 30 * DAY;
  const from = await blockBefore(direct(answers), wanted, 1, head);
  assert.ok(timeAt(from) <= wanted && timeAt(from) > wanted - DAY);
  assert.equal(await blockBefore(direct(answers), wanted, HEAD - 50, head), HEAD - 50);
  // A chain that was ten times faster early on: the first guess lands too late and has to move back.
  const uneven = { eth_getBlockByNumber: ([tag]) => ({ timestamp: hex(NOW - Math.floor(Number(tag) > HEAD - 1e6 ? (HEAD - Number(tag)) / 100 : 1e4 + (HEAD - 1e6 - Number(tag)) / 10)) }) };
  const start = await blockBefore(direct(uneven), NOW - DAY, 1, { number: hex(HEAD), timestamp: hex(NOW) });
  assert.ok(Number(uneven.eth_getBlockByNumber([hex(start)]).timestamp) <= NOW - DAY);
});

test("a node must hold each assertion's block with its send root", async () => {
  const parent = direct(chain(week));
  const events = await readEvents(parent, await both(parent, 1));
  assert.deepEqual(await compare(direct(node({ 1: 2001, 2: 2002, 3: 2003 })), events), []);
  const wrong = await compare(direct(node({ 1: 2001, 2: 7 })), events);
  assert.deepEqual(wrong.map((event) => event.assertion), [hash(2), hash(3)]);
  await assert.rejects(compare(direct(node({}, { currentBlock: "0x1" })), events), /catching up/);
});

test("findings name a pause, a rival, an unknown state, a stranger and missed days", () => {
  const summary = summarize([
    { kind: "posted", by: OURS, time: NOW - DAY, assertion: "0x1", parent: "0x0" },
    { kind: "confirmed", by: THEIRS, time: NOW, assertion: "0x1" },
  ]);
  const base = { paused: false, open: false, allowed: [OURS], summary };
  assert.deepEqual(findings(base), []);
  assert.match(findings({ ...base, paused: true })[0], /paused/);
  assert.match(findings({ ...base, unknown: [{ assertion: "0x1" }] })[0], /does not have the state asserted in 0x1/);
  assert.match(findings({ ...base, summary: { ...summary, rivals: [{ parent: "0x0", assertions: ["0x1", "0x2"] }] } })[0], /2 rival assertions on 0x0/);
  const stranger = findings({ ...base, wanted: THEIRS });
  assert.equal(stranger.length, 2);
  assert.match(stranger[0], /not on the allowlist/);
  assert.match(stranger[1], /nothing on 1 of 2 days/);
  assert.equal(findings({ ...base, open: true, wanted: THEIRS }).length, 1);
  assert.match(findings({ ...base, summary: summarize([]), wanted: OURS })[0], /nothing to check/);
});

test("options are checked before anything is read", () => {
  assert.deepEqual(parse([]), { network: "mainnet", days: 30, validator: undefined });
  assert.equal(parse(["--validator", `0x${"AB".repeat(20)}`]).validator, `0x${"ab".repeat(20)}`);
  for (const bad of [["--days", "0"], ["--days", "1.5"], ["--days"], ["--network", "devnet"], ["--validator", "0x1"], ["--node", "localhost:10000"], ["--what", "1"]]) {
    assert.throws(() => parse(bad), Error, bad.join(" "));
  }
});

test("the client retries a refusal, matches batch answers by id and keeps the URL's path out of errors", async (t) => {
  const answers = { echo: ([n]) => n };
  const once = client(await serve(t, answers, { refuse: 1 }), { wait: 1 });
  const calls = Array.from({ length: 60 }, (_, i) => ["echo", [i]]);
  assert.deepEqual(await once.batch(calls), calls.map(([, [n]]) => n));
  const never = client(`${await serve(t, answers, { refuse: 99 })}/secret-key`, { retries: 1, wait: 1 });
  await assert.rejects(never.rpc("echo", [1]), (error) => /HTTP 429/.test(error.message) && !error.message.includes("secret-key"));
});

test("the command exits 0 when all is well, 1 on a finding and 2 when it cannot read", async (t) => {
  const rpc = await serve(t, chain(week));
  const [good, bad, gone, fine, other, wrongChain] = await Promise.all([
    serve(t, node({ 1: 2001, 2: 2002, 3: 2003 })),
    serve(t, node({ 1: 2001, 2: 2002 })),
    serve(t, node({}, { currentBlock: "0x1" })),
    run("--rpc", rpc, "--days", "7", "--validator", OURS),
    run("--rpc", rpc, "--days", "7", "--validator", THEIRS),
    serve(t, chain(week, { chainId: 1 })),
  ]);
  assert.equal(fine.code, 0, fine.out + fine.err);
  assert.match(fine.out, /3 posted, 0 confirmed, on 3 of 3 days with assertions/);
  assert.match(fine.out, /Not compared with a node/);
  assert.equal(other.code, 1);
  assert.match(other.out, /not on the allowlist, no stake/);
  assert.match(other.out, /FAIL .* is not on the allowlist/);
  const [compared, differs, behind, elsewhere, usage] = await Promise.all([
    run("--rpc", rpc, "--days", "7", "--node", good),
    run("--rpc", rpc, "--days", "7", "--node", bad),
    run("--rpc", rpc, "--days", "7", "--node", gone),
    run("--rpc", wrongChain),
    run("--days", "0"),
  ]);
  const before = created(4, 3, OURS, NOW - 7 * DAY - 300);
  const [halted, anyone] = await Promise.all([serve(t, chain([before, ...week], { paused: true })), serve(t, chain(week, { open: true }))]);
  const [stopped, unlisted] = await Promise.all([run("--rpc", halted, "--days", "7"), run("--rpc", anyone, "--days", "7", "--validator", OURS)]);
  assert.equal(stopped.code, 1);
  assert.match(stopped.out, /FAIL the rollup is paused/);
  assert.match(stopped.out, /7 days: 3 posted, 2 confirmed/);
  assert.equal(unlisted.code, 0);
  assert.match(unlisted.out, /Anyone with the stake may validate/);
  assert.equal(compared.code, 0, compared.out + compared.err);
  assert.match(compared.out, /3 of 3/);
  assert.equal(differs.code, 1);
  assert.match(differs.out, /2 of 3/);
  assert.deepEqual([behind.code, elsewhere.code, usage.code], [2, 2, 2]);
  assert.match(elsewhere.err, /chain 1, expected 4663/);
});
