import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { readFileSync } from "node:fs";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, beforeEach, describe, it } from "node:test";
import { fileURLToPath } from "node:url";

import { decodeFunctionData, encodeFunctionResult, toHex } from "viem";

import { taskBoardAbi } from "../dist/abi.js";
import { NETWORKS } from "../dist/deployments.js";
import { parseRehearsalBrief, rehearse } from "../dist/rehearse.js";

const fixture = (name) => JSON.parse(readFileSync(new URL(`./fixtures/panel/${name}.json`, import.meta.url), "utf8"));
const LEVELS = ["Best", "Fine", "Bad"];
const BRIEF = { title: "T", brief: "B", levels: LEVELS, passIndex: 1 };
const said = (probabilities) => ({ choices: [{ message: { content: JSON.stringify({ probabilities }) } }] });

describe("rehearsing a brief", () => {
  const asked = [];
  let answers = [];
  const answering = async (url, init) => {
    asked.push({ url: String(url), ...init, body: JSON.parse(init.body) });
    return Response.json(answers.shift() ?? said({ 0: 0.1, 1: 0.2, 2: 0.7 }));
  };
  beforeEach(() => {
    asked.length = 0;
    answers = [];
  });
  const put = (brief, result, target = {}) => rehearse({ brief, result, barBps: 8000, target: { baseUrl: "https://model.example/v1", model: "own/model", fetch: answering, ...target } });
  const missing = async (brief, result) => (await put({ ...BRIEF, brief }, result)).request.missing.map((m) => m.field);

  // The records were made by the brain's decideGrade and askOpinion, so their requestHash is the brain's own hash of what a judge was sent.
  for (const name of ["weighted-grade", "shape-grade"]) {
    it(`sends the request the brain sent its judge, byte for byte: ${name}`, async () => {
      const { brief, record } = fixture(name);
      const { result } = JSON.parse(record.request.state);
      const r = await put(brief, result, { model: record.second.model });
      assert.equal(r.request.sentHash, record.second.requestHash);
      assert.deepEqual(r.request.missing, []);
      assert.equal(r.shape?.outcome, record.shape);
    });
  }

  it("counts the paid levels, lowest first, and holds each answer to the bar", async () => {
    answers = [said({ 0: 0.2, 1: 0.5, 2: 0.3 }), said({ 0: 0.2001, 1: 0.4999, 2: 0.3 }), said({ 0: 1, 1: 0, 2: 0 })];
    const r = await put(BRIEF, "work", { runs: 3 });
    assert.deepEqual(r.levels, [{ level: "Bad", paid: false }, { level: "Fine", paid: true }, { level: "Best", paid: true }]);
    assert.deepEqual(r.runs.map((x) => [x.run, x.top.option, x.paid, x.reaches, x.accepted]), [[1, "1", 0.8, true, true], [2, "1", 0.7999, false, false], [3, "0", 0, false, false]]);
    const top = await put({ ...BRIEF, passIndex: 0 }, "work");
    assert.deepEqual([top.levels.map((l) => l.paid), top.runs[0].paid], [[false, false, true], 0.7]);
  });

  it("accepts no answer for a result that fails the brief's schema", async () => {
    const brief = { ...BRIEF, brief: 'Total?\n\n```json schema\n{"type":"object","required":["total"],"properties":{"total":{"type":"number"}}}\n```' };
    const failed = await put(brief, '{"total":"9"}');
    assert.deepEqual(failed.shape, { outcome: "failed", problems: ["result.total is string, the schema asks for number"] });
    assert.deepEqual([failed.runs[0].paid, failed.runs[0].reaches, failed.runs[0].accepted], [0.9, true, false]);
    const passed = await put(brief, '{"total":9}');
    assert.deepEqual([passed.shape, passed.runs[0].accepted], [{ outcome: "passed" }, true]);
    assert.match(asked[1].body.messages[1].content, /The shape field is BrainChain's own check/);
  });

  it("names what BrainChain would add, and adds nothing in its place", async () => {
    const checks = "Write f.\n\n```python checks\nassert f(1) == 2\n```";
    const key = `Read it.\n\n\`\`\`answer key\n${JSON.stringify({ sha256: "ab".repeat(32), match: "exact" })}\n\`\`\``;
    assert.deepEqual(await missing(checks, "no code"), ["execution"]);
    assert.deepEqual(await missing("B", "```python\nprint(1)\n```"), ["execution"]);
    assert.deepEqual(await missing("B", "```js\nlet a\n```"), ["execution"]);
    assert.deepEqual(await missing("B", "```python\n\n```"), []);
    assert.deepEqual(await missing("B", "```sql\nselect 1\n```"), []);
    assert.deepEqual(await missing(key, "9"), ["key"]);
    assert.deepEqual(await missing("See https://example.com/a", "As https://example.com/b says."), ["sources"]);
    assert.deepEqual(await missing("See https://example.com/a", "```sh\ncurl https://example.com/b\n```"), []);
    assert.deepEqual(await missing(checks, "```python\ndef f(x): return x + 1\n```\nFrom https://example.com/b"), ["execution", "sources"]);
    for (const { body } of asked) assert.doesNotMatch(body.messages[1].content, /The (execution|key|sources) field/);
  });

  it("reports a reply without probabilities as no answer", async () => {
    answers = [{ choices: [{ message: { content: "Looks good." } }] }];
    const { runs } = await put(BRIEF, "work");
    assert.deepEqual([runs[0].status, runs[0].content, runs[0].paid, runs[0].accepted], ["off-schema", "Looks good.", undefined, undefined]);
  });

  it("refuses a result BrainChain would not take, and asks no model", async () => {
    await assert.rejects(put(BRIEF, " \n"), /^Error: the result is empty$/);
    await assert.rejects(put(BRIEF, "é".repeat(50_001)), /100002 bytes; BrainChain takes at most 100000/);
    await put(BRIEF, "é".repeat(50_000));
    assert.equal(asked.length, 1);
  });

  describe("reading the brief", () => {
    const read = (fields) => parseRehearsalBrief(JSON.stringify({ title: " T ", brief: "B\n", levels: LEVELS, ...fields }));

    it("reads one with a passIndex as published, and one without as the desk takes a task", () => {
      assert.deepEqual(read({ passIndex: 0 }), { title: " T ", brief: "B\n", levels: LEVELS, passIndex: 0 });
      assert.deepEqual(read({ levels: [" Best", "Fine", "Bad"] }), { title: "T", brief: "B", levels: LEVELS, passIndex: 1 });
      assert.equal(read({ levels: ["Good", "Bad"] }).passIndex, 0);
      const ten = Array.from({ length: 10 }, (_, i) => `L${i}`);
      assert.equal(read({ levels: ten, passIndex: 8 }).levels.length, 10);
    });

    it("says what is wrong with one BrainChain would not take", () => {
      const four = ["a", "b", "c", "d"];
      const cases = [
        [{ title: "" }, /title must be 1 to 120/],
        [{ title: "x".repeat(121) }, /title must be 1 to 120/],
        [{ brief: "x".repeat(32_001) }, /brief field, must be 1 to 32000/],
        [{ brief: 7 }, /brief field, must be 1 to 32000/],
        [{ levels: ["one"] }, /levels must be 2 to 3 .*can hold 10/],
        [{ levels: four }, /levels must be 2 to 3/],
        [{ levels: ["a", " "] }, /levels must be 2 to 3/],
        [{ levels: ["a", "x".repeat(201)] }, /1 to 200 characters/],
        [{ levels: [...four, ...four, ...four], passIndex: 1 }, /levels must be 2 to 10 .*best first$/],
        [{ passIndex: 2 }, /from 0 to 1: the last level is never paid/],
        [{ passIndex: -1 }, /from 0 to 1/],
        [{ passIndex: 0.5 }, /from 0 to 1/],
        [{ brief: "Prove it.\n\n```lean check\n{}\n```" }, /Lean check decides it by rule/],
      ];
      for (const [fields, message] of cases) assert.throws(() => read(fields), message, JSON.stringify(fields).slice(0, 80));
      assert.throws(() => parseRehearsalBrief("title: T"), /not JSON/);
      assert.throws(() => parseRehearsalBrief("null"), /title must be/);
    });
  });

  describe("on the command line", () => {
    const cli = fileURLToPath(new URL("../dist/cli.js", import.meta.url));
    const KEY = "sk-cli-0a1b2c3d4e5f60718293";
    const run = (args, env = {}) => new Promise((resolve) => execFile(process.execPath, [cli, ...args], { env: { ...process.env, ...env } }, (error, stdout, stderr) => resolve({ code: error?.code ?? 0, stdout, stderr })));
    const bodies = [];
    const calls = [];
    let dir, server, base, chainId, reply;
    before(async () => {
      dir = await mkdtemp(join(tmpdir(), "rehearse-"));
      await writeFile(join(dir, "brief.json"), JSON.stringify(BRIEF));
      await writeFile(join(dir, "result.md"), "the work\n");
      server = createServer((request, response) => {
        let text = "";
        request.on("data", (chunk) => (text += chunk));
        request.on("end", () => {
          const body = JSON.parse(text);
          const answer = (status, value) => response.writeHead(status, { "content-type": "application/json" }).end(JSON.stringify(value));
          if (request.url === "/v1/chat/completions") {
            bodies.push({ authorization: request.headers.authorization, body });
            return answer(reply?.status ?? 200, reply?.body ?? said({ 0: 0.05, 1: 0.15, 2: 0.8 }));
          }
          calls.push(body);
          const result =
            body.method === "eth_chainId"
              ? toHex(chainId)
              : encodeFunctionResult({ abi: taskBoardAbi, functionName: decodeFunctionData({ abi: taskBoardAbi, data: body.params[0].data }).functionName, result: [1500, 8500, 8000, 0n, 0n, 0n, 0n, 0n, 0n] });
          answer(200, { jsonrpc: "2.0", id: body.id, result });
        });
      });
      await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
      base = `http://127.0.0.1:${server.address().port}`;
    });
    after(async () => {
      server.close();
      await rm(dir, { recursive: true });
    });
    beforeEach(() => {
      bodies.length = calls.length = 0;
      chainId = 274663;
      reply = undefined;
    });
    const line = (...more) => ["rehearse", "mainnet", join(dir, "brief.json"), join(dir, "result.md"), "--rpc", base, "--base-url", `${base}/v1`, "--model", "own/model", ...more];

    it("prints each level's share beside the bar the active board sets", async () => {
      const { code, stdout, stderr } = await run(line("--api-key-env", "REHEARSE_TEST_KEY"), { REHEARSE_TEST_KEY: KEY });
      assert.equal(code, 0, stderr);
      assert.equal(calls.find((c) => c.method === "eth_call").params[0].to.toLowerCase(), NETWORKS.mainnet.sets[0].board.toLowerCase());
      assert.deepEqual(bodies.map((b) => b.authorization), [`Bearer ${KEY}`]);
      assert.match(bodies[0].body.messages[1].content, /"result":"the work\\n"/);
      assert.doesNotMatch(stdout + stderr, new RegExp(KEY));
      assert.match(stdout, /^Rehearsal of "T", at the grade bar of 85% a task posted on BrainChain mainnet now gets\n/);
      assert.match(stdout, /\n {2}0 {2}not paid {2}Bad\n {2}1 {2}paid {6}Fine\n {2}2 {2}paid {6}Best\n/);
      assert.match(stdout, /\n {2}run 1 {2}level 0 5%, level 1 15%, level 2 80%\n {9}95% on a paid level: reaches the 85% bar\n/);
      assert.match(stdout, /\n1 of 1 run answered; on its own, 1 would have the result accepted\.\nNot shown: how BrainChain would grade this result\. .*does not predict the grade\.\n$/);
    });

    it("prints one object with --json, and exits 1 when no run answered", async () => {
      const ok = await run(line("--runs", "2", "--json"));
      const out = JSON.parse(ok.stdout);
      assert.deepEqual([ok.code, out.chainId, out.barBps, out.summary, bodies.length], [0, 274663, 8500, { runs: 2, answered: 2, accepted: 2 }, 2]);
      reply = { status: 500, body: { error: "down" } };
      const down = await run(line("--json"));
      assert.deepEqual([down.code, JSON.parse(down.stdout).summary], [1, { runs: 1, answered: 0, accepted: 0 }]);
    });

    it("checks the command line and both files before it asks a model", async () => {
      await writeFile(join(dir, "bad.json"), "{}");
      const at = (brief, result = "result.md") => ["rehearse", "mainnet", join(dir, brief), join(dir, result), "--rpc", base, "--base-url", `${base}/v1`, "--model", "m"];
      const cases = [
        [["rehearse", "mainnet", "brief.json"], 2, /^rehearse needs a network, a brief file and a result file\n/],
        [[...line(), "extra"], 2, /^Too many arguments\n/],
        [line("--judge", "x"), 2, /^--judge goes with replay\n/],
        [line("--set", "v3-6"), 2, /^rehearse does not take --set\n/],
        [line("--offline"), 2, /^rehearse does not take --offline\n/],
        [["rehearse", "mainnet", "a", "b", "--model", "m"], 2, /^rehearse needs --base-url/],
        [["rehearse", "mainnet", "a", "b", "--base-url", base], 2, /^rehearse needs --model/],
        [at("none.json"), 1, /^could not read .*none\.json/],
        [at("brief.json", "none.md"), 1, /^could not read .*none\.md/],
        [at("bad.json"), 1, /^the brief's title must be/],
      ];
      const results = await Promise.all(cases.map(([args]) => run(args)));
      cases.forEach(([args, code, message], i) => {
        assert.equal(results[i].code, code, args.join(" "));
        assert.match(results[i].stderr, message);
      });
      chainId = 1;
      const other = await run(line());
      assert.deepEqual([other.code, other.stderr], [2, "The RPC serves chain 1, not BrainChain mainnet (274663)\n"]);
      assert.equal(bodies.length, 0);
    });
  });
});
