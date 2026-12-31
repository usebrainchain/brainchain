import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, describe, it } from "node:test";
import { fileURLToPath } from "node:url";

import { encodeAbiParameters, encodeEventTopics, keccak256, parseAbiParameters, toBytes, toHex } from "viem";

import { decisionLogAbi } from "../dist/abi.js";
import { NETWORKS } from "../dist/deployments.js";
import { decisionsAt, openAll, reportOf, tableOf } from "../scripts/open-records.mjs";

const set = { key: "v3-6", fromBlock: 5, log: "0x2222222222222222222222222222222222222222" };
const events = (...ids) => ids.map((id) => ({ args: { id: BigInt(id) } }));
const chain = (count, found, asked = []) => ({
  readContract: async (call) => (asked.push(call), BigInt(count)),
  getContractEvents: async (call) => (asked.push(call), found),
});
const quick = { rate: 1000, pauseMs: 0 };

describe("the decisions", () => {
  it("are the log's own, up to one block", async () => {
    const asked = [];
    assert.equal((await decisionsAt(chain(2, events(1, 2), asked), set, 90n)).length, 2);
    assert.equal(asked[0].blockNumber, 90n);
    assert.deepEqual([asked[1].fromBlock, asked[1].toBlock, asked[1].address], [5n, 90n, set.log]);
  });

  it("are refused when the RPC leaves one out or gives one twice", async () => {
    await assert.rejects(decisionsAt(chain(3, events(1, 2)), set, 90n), /counts 3 decisions, and the RPC returned 2/);
    await assert.rejects(decisionsAt(chain(2, events(1, 2, 2)), set, 90n), /counts 2/);
  });
});

describe("the reading", () => {
  it("keeps the order, and tries again only what did not open or did not match", async () => {
    const asked = [];
    const answers = { a: ["matched"], b: ["unopened", "matched"], c: ["withheld"], d: ["different", "withheld"], e: ["unopened", "unopened"] };
    const results = await openAll(Object.keys(answers), async (name) => (asked.push(name), { state: answers[name].shift() }), quick);
    assert.deepEqual(results.map((r) => r.state), ["matched", "matched", "withheld", "withheld", "unopened"]);
    assert.deepEqual(asked.slice(5).sort(), ["b", "d", "e"]);
  });

  it("gives an RPC that failed a second try, then ends the run", async () => {
    let calls = 0;
    const flaky = async () => {
      if (++calls === 1) throw new Error("rpc down");
      return { state: "matched" };
    };
    assert.deepEqual(await openAll(["a"], flaky, quick), [{ state: "matched" }]);
    await assert.rejects(openAll(["a"], async () => { throw new Error("rpc down"); }, quick), /rpc down/);
  });

  it("starts no more than its rate a second", async () => {
    const starts = [];
    await openAll(Array(11).fill("a"), async () => (starts.push(performance.now()), { state: "matched" }), { rate: 50, pauseMs: 0 });
    assert.ok(starts.at(-1) - starts[0] >= 190, `${starts.at(-1) - starts[0]} ms`);
  });
});

describe("the report", () => {
  const rows = [
    { set: "v3-7", id: 1, state: "matched" },
    { set: "v3-6", id: 1, state: "withheld", why: "not accepted" },
    { set: "v3-6", id: 2, state: "different", why: "a | b" },
    { set: "v3-6", id: 3, state: "unopened", why: "status 404" },
  ];
  const report = { network: "mainnet", block: 90, readAt: "2026-12-31T13:00:00.000Z", ...reportOf(["v3-7", "v3-6"], rows) };

  it("counts each set and all of them, and lists what needs a look", () => {
    assert.deepEqual(report.total, { decisions: 4, matched: 1, withheld: 1, different: 1, unopened: 1 });
    assert.deepEqual(report.sets[1], { set: "v3-6", decisions: 3, matched: 0, withheld: 1, different: 1, unopened: 1 });
    assert.deepEqual(report.problems.map((p) => p.id), [2, 3]);
  });

  it("prints as a table", () => {
    const table = tableOf(report);
    assert.match(table, /up to block 90, records read 2026-12-31 13:00 UTC/);
    assert.match(table, /^\| v3-6 \| 3 \| 0 \| 1 \| 1 \| 1 \|$/m);
    assert.match(table, /^\| All \| 4 \| 1 \| 1 \| 1 \| 1 \|$/m);
    assert.match(table, /^\| v3-6 \| 2 \| different \| a \\\| b \|$/m);
    assert.match(table, /^\| v3-6 \| 3 \| not opened \| status 404 \|$/m);
    assert.doesNotMatch(table, /not accepted/);
  });
});

describe("the command", () => {
  const active = NETWORKS.mainnet.sets[0];
  const record = '{"answer":"accept"}';
  let server;
  let base;
  let served;
  before(async () => {
    server = createServer(async (request, response) => {
      if (request.method === "GET") return response.writeHead(served === undefined ? 404 : 200).end(served);
      let body = "";
      for await (const chunk of request) body += chunk;
      const { id, method } = JSON.parse(body);
      const result = { eth_chainId: toHex(NETWORKS.mainnet.chainId), eth_blockNumber: toHex(active.fromBlock + 9), eth_call: toHex(1n, { size: 32 }), eth_getLogs: [logged()] }[method];
      response.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify({ jsonrpc: "2.0", id, result }));
    });
    await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
    base = `http://127.0.0.1:${server.address().port}`;
  });
  after(() => server.close());

  const zero = `0x${"0".repeat(64)}`;
  const logged = () => ({
    address: active.log,
    topics: encodeEventTopics({ abi: decisionLogAbi, eventName: "Recorded", args: { id: 1n, kind: 2, subject: zero } }),
    data: encodeAbiParameters(parseAbiParameters("bytes32, bytes32, uint16, bytes32, string"), [zero, zero, 9000, keccak256(toBytes(record)), `${base}/r.json`]),
    blockNumber: toHex(active.fromBlock + 1),
    transactionHash: zero,
    transactionIndex: "0x0",
    blockHash: zero,
    logIndex: "0x0",
    removed: false,
  });

  // The stub's RPC goes first, so no argument a test gets wrong can start a run against the live chain.
  const run = async (...args) => {
    const child = spawn(process.execPath, [fileURLToPath(new URL("../scripts/open-records.mjs", import.meta.url)), "--rpc", base, "--pause", "0", ...args]);
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (chunk) => (stdout += chunk));
    child.stderr.on("data", (chunk) => (stderr += chunk));
    const [status] = await once(child, "close");
    return { status, stdout, stderr };
  };

  it("exits 0 when every record matched, and writes the counts where it is told to", async () => {
    served = record;
    const dir = await mkdtemp(join(tmpdir(), "open-records-"));
    const [out, summary] = [join(dir, "out.json"), join(dir, "summary.md")];
    await writeFile(summary, "before\n");
    const { status, stdout } = await run("--set", active.key, "--out", out, "--summary", summary);
    assert.equal(status, 0);
    const report = JSON.parse(await readFile(out, "utf8"));
    assert.deepEqual([report.network, report.block, report.problems], ["mainnet", active.fromBlock + 9, []]);
    assert.deepEqual(report.sets, [{ set: active.key, decisions: 1, matched: 1, withheld: 0, different: 0, unopened: 0 }]);
    assert.equal(await readFile(summary, "utf8"), `before\n${stdout.trimEnd()}\n`);
    await rm(dir, { recursive: true });
  });

  it("exits 1 when a record is gone or changed", async () => {
    for (const [body, said] of [[undefined, /\| 1 \| not opened \| .*status 404/], ['{"answer":"reject"}', /\| 1 \| different \| its hash/]]) {
      served = body;
      const { status, stdout } = await run("--set", active.key);
      assert.equal(status, 1);
      assert.match(stdout, said);
    }
  });

  it("exits 2 on bad arguments", async () => {
    for (const [args, said] of [[["--rate", "21"], /1 to 20/], [["--rate", "0"], /1 to 20/], [["--rate", ""], /1 to 20/], [["--pause", "601"], /0 to 600/], [["--pause", ""], /0 to 600/], [["--set", "v9"], /--set is one of v3-7, v3-6/], [["--network", "toString"], /mainnet or testnet/], [["--network", "testnet"], /does not serve/], [["--nope"], /nope/]]) {
      const { status, stderr } = await run(...args);
      assert.equal(status, 2, args.join(" "));
      assert.match(stderr, said);
    }
  });

  it("exits 2, not 1, when the chain cannot be read", async () => {
    const { status, stdout } = await run("--rpc", "http://127.0.0.1:1");
    assert.equal(status, 2);
    assert.equal(stdout, "");
  });
});
