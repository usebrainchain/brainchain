import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, describe, it } from "node:test";
import { fileURLToPath } from "node:url";

import { createPublicClient } from "viem";

import { canonicalStringify } from "../dist/canonical.js";
import { parseEvidence, readEvidence, SET_CONTRACTS, verifyUpgrade } from "../dist/upgrade.js";
import { rpcTransport } from "../dist/verify.js";

const CLI = fileURLToPath(new URL("../dist/cli.js", import.meta.url));
const LIVE = fileURLToPath(new URL("../../../deployments/evidence/3.6.0.json", import.meta.url));
const sha256 = (data) => createHash("sha256").update(data).digest("hex");
const COMMIT = "a".repeat(40);
const CHAIN = 274663;
const roles = Object.keys(SET_CONTRACTS);
const addressOf = (role) => `0x${String(roles.indexOf(role) + 1).repeat(40)}`;
const codeOf = (role) => `60${String(roles.indexOf(role) + 1).padStart(2, "0")}`;
const hashOf = (role) => sha256(Buffer.from(codeOf(role), "hex"));
const copy = (value) => JSON.parse(JSON.stringify(value));

const listen = async (server) => {
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  return `http://127.0.0.1:${server.address().port}`;
};

/** A proof kit and the verdicts of its run, as brainchain-contract-proofs publishes them. */
function kitOf(role, theorems, { contract = {}, verdict = {}, run = {} } = {}) {
  const kit = { format: 2, name: `set-${role}`, contract: { chainId: CHAIN, address: addressOf(role), block: 1, codeSha256: hashOf(role), codeBytes: 2, ...contract } };
  const id = sha256(canonicalStringify(kit));
  const verdicts = theorems.map((decl) => ({ decl, accepted: true, axioms: ["propext", "Quot.sound"], codeSha256: hashOf(role), ...verdict }));
  const files = { kit: JSON.stringify(kit, null, 2), verdicts: JSON.stringify({ kit: id, verdicts, ...run }, null, 2) };
  const path = `kits/${role}`;
  return { files: { [`${path}/kit.json`]: files.kit, [`${path}/verdicts.json`]: files.verdicts }, entry: { contract: role, path, kit: id, verdicts: sha256(files.verdicts) } };
}

describe("an upgrade's evidence", () => {
  const codes = new Map();
  let files = {};
  let node;
  let host;
  let raw;
  let client;
  let rpc;

  before(async () => {
    node = createServer((request, response) => {
      let text = "";
      request.on("data", (chunk) => (text += chunk));
      request.on("end", () => {
        const { id, method, params } = JSON.parse(text);
        const result = method === "eth_chainId" ? `0x${CHAIN.toString(16)}` : method === "eth_getCode" ? codes.get(params[0].toLowerCase()) : undefined;
        const reply = result === undefined ? { error: { code: -32000, message: `no ${method} here` } } : { result };
        response.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify({ jsonrpc: "2.0", id, ...reply }));
      });
    });
    host = createServer((request, response) => {
      const body = files[request.url.replace(`/usebrainchain/proofs/${COMMIT}/`, "")];
      response.writeHead(body === undefined ? 404 : 200).end(body);
    });
    [rpc, raw] = await Promise.all([listen(node), listen(host)]);
    client = createPublicClient({ transport: rpcTransport("BrainChain", rpc) });
  });
  after(() => Promise.all([node, host].map((server) => new Promise((resolve) => server.close(resolve)))));

  function evidence(kits) {
    files = Object.assign({}, ...kits.map((k) => k.files));
    codes.clear();
    for (const role of roles) codes.set(addressOf(role), `0x${codeOf(role)}`);
    return {
      format: 1,
      release: "3.8.0",
      chainId: CHAIN,
      contracts: Object.fromEntries(roles.map((role) => [role, { address: addressOf(role), codeSha256: hashOf(role) }])),
      proofs: { repository: "https://github.com/usebrainchain/proofs", commit: COMMIT, kits: kits.map((k) => k.entry) },
      tests: { repository: "https://github.com/usebrainchain/brainchain", commit: "b".repeat(40), command: "forge test", passed: 704, failed: 0, skipped: 28 },
    };
  }
  const check = async (value) => {
    const { checks } = await verifyUpgrade(client, { from: "test", evidenceHash: "0x", evidence: value }, { raw });
    return Object.fromEntries(checks.map((c) => [c.name, c]));
  };
  const good = () => evidence([kitOf("board", ["Board.pays", "Board.refunds"]), kitOf("gate", ["Gate.vetoes"])]);

  it("holds the code on chain and the proofs about it, and says what has no proof", async () => {
    const checks = await check(good());
    for (const role of roles) assert.equal(checks[`code-${role}`].status, "ok");
    assert.equal(checks["proofs-board"].status, "ok");
    assert.match(checks["proofs-board"].message, /^TaskBoard: 2 theorems about this code/);
    assert.match(checks["proofs-gate"].message, /^GuardianGate: 1 theorem about/);
    for (const role of ["log", "executor", "models", "staking", "bonds"]) assert.equal(checks[`proofs-${role}`].status, "skip");
    assert.equal(checks.tests.status, "skip");
    assert.match(checks.tests.message, /704 passed, 0 failed, 28 skipped.*run `forge test` at .*\/tree\/b{40}$/);
  });

  it("fails on code that is not the code on chain", async () => {
    const value = good();
    codes.set(addressOf("bonds"), "0x6001");
    codes.set(addressOf("log"), "0x");
    const checks = await check(value);
    assert.equal(checks["code-bonds"].status, "fail");
    assert.equal(checks["code-log"].status, "fail");
    assert.match(checks["code-log"].message, /has no code/);
    codes.delete(addressOf("models"));
    assert.equal((await check(value))["code-models"].status, "error");
  });

  const refused = {
    "about another address": [{ contract: { address: addressOf("log") } }, /about other code/],
    "about another chain": [{ contract: { chainId: 1 } }, /about other code/],
    "about other bytes": [{ contract: { codeSha256: "0".repeat(64) } }, /about other code/],
    "the kernel refused": [{ verdict: { accepted: false } }, /Board\.pays was not accepted/],
    "checked against other bytes": [{ verdict: { codeSha256: "0".repeat(64) } }, /checked against other code/],
    "that rests on sorry": [{ verdict: { axioms: ["propext", "sorryAx"] } }, /rests on sorryAx/],
    "that lists no axioms": [{ verdict: { axioms: undefined } }, /rests on an unlisted axiom/],
    "with the run of another kit": [{ run: { kit: "0".repeat(64) } }, /run of another kit/],
    "with no verdict": [{ run: { verdicts: [] } }, /holds no verdict/],
  };
  for (const [what, [change, message]] of Object.entries(refused)) {
    it(`fails on a proof ${what}`, async () => {
      const { "proofs-board": proof } = await check(evidence([kitOf("board", ["Board.pays"], change)]));
      assert.equal(proof.status, "fail");
      assert.match(proof.message, message);
    });
  }

  it("fails on a proof file changed since, and reports one it cannot read as an error", async () => {
    const value = good();
    files["kits/board/verdicts.json"] += "\n";
    files["kits/gate/kit.json"] = files["kits/gate/kit.json"].replace('"block": 1', '"block": 2');
    const changed = await check(value);
    assert.match(changed["proofs-board"].message, /verdicts\.json is not the file the evidence names/);
    assert.match(changed["proofs-gate"].message, /kit\.json is not the kit the evidence names/);
    delete files["kits/gate/kit.json"];
    assert.equal((await check(value))["proofs-gate"].status, "error");
  });

  it("fails on a test run that failed or ran nothing", async () => {
    for (const tests of [{ failed: 1 }, { passed: 0 }]) {
      const value = good();
      Object.assign(value.tests, tests);
      assert.equal((await check(value)).tests.status, "fail");
    }
  });

  it("refuses a file without proofs or tests, or with a path outside its commit", () => {
    const value = good();
    assert.equal(typeof parseEvidence(value), "object");
    const wrong = [
      [(v) => (v.format = 2), /format/],
      [(v) => delete v.release, /release/],
      [(v) => delete v.chainId, /chainId/],
      [(v) => delete v.contracts.gate, /contracts\.gate/],
      [(v) => (v.contracts.log.address = "0x12"), /contracts\.log/],
      [(v) => delete v.proofs, /proofs needs/],
      [(v) => (v.proofs.kits = []), /no Lean proof/],
      [(v) => (v.proofs.commit = "main"), /full commit/],
      [(v) => (v.proofs.repository = "https://example.com/a/b"), /GitHub/],
      [(v) => (v.proofs.kits[0].path = "../../other/main/kits"), /each proof kit/],
      [(v) => (v.proofs.kits[0].contract = "toString"), /each proof kit/],
      [(v) => (v.proofs.kits = Array(65).fill(v.proofs.kits[0])), /more than 64/],
      [(v) => delete v.tests, /tests needs/],
      [(v) => (v.tests.passed = "704"), /tests needs/],
    ];
    for (const [change, message] of wrong) {
      const changed = copy(value);
      change(changed);
      assert.match(parseEvidence(changed), message);
    }
    for (const other of [undefined, [], "evidence"]) assert.equal(typeof parseEvidence(other), "string");
  });

  it("names the hash of the file's bytes, and reads the evidence published for 3.6.0", async () => {
    const { evidenceHash, evidence: live } = await readEvidence(client, LIVE);
    assert.equal(evidenceHash, `0x${sha256(await readFile(LIVE))}`);
    assert.equal(live.release, "3.6.0");
    assert.equal(live.proofs.kits.length, 7);
  });

  it("answers on the command line", async (t) => {
    const run = (...args) =>
      new Promise((resolve) => execFile(process.execPath, [CLI, "upgrade", ...args], (error, stdout, stderr) => resolve({ status: error?.code ?? 0, stdout, stderr })));
    const dir = await mkdtemp(join(tmpdir(), "upgrade-"));
    t.after(() => rm(dir, { recursive: true }));
    const file = join(dir, "evidence.json");
    const value = good();
    value.proofs.kits = [];
    await writeFile(file, JSON.stringify(value));
    const empty = await run(file, "--rpc", rpc);
    assert.equal(empty.status, 1);
    assert.match(empty.stderr, /names no Lean proof/);

    await writeFile(file, JSON.stringify({ ...good(), chainId: 1 }));
    assert.equal((await run(file, "--rpc", rpc)).status, 2);
    await writeFile(file, JSON.stringify({ ...good(), chainId: 274630 }));
    assert.match((await run(file, "--rpc", rpc)).stderr, /serves chain 274663, and the evidence is about chain 274630/);
    assert.match((await run()).stderr, /Name the evidence file/);
    assert.match((await run(file, "--offline")).stderr, /upgrade takes only --rpc and --json, not --offline/);
    assert.match((await run(file, "--quote", "q.json")).stderr, /not --quote/);
  });
});
