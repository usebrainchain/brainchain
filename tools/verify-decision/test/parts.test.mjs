import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, describe, it } from "node:test";
import { fileURLToPath } from "node:url";

import { createPublicClient, decodeFunctionData, encodeErrorResult, encodeFunctionResult, http, pad, parseAbi, toHex, zeroHash } from "viem";
import { privateKeyToAccount } from "viem/accounts";

import { taskBoardAbi } from "../dist/abi.js";
import { NETWORKS } from "../dist/deployments.js";
import { MAX_PARTS, parseParts, partMessage, partsMessage, verifyParts } from "../dist/parts.js";
import { SERVICES } from "../dist/verify.js";

// Made by brainchain-worker's sign-part and name-helpers, whose tests hold the same file.
const FIXTURE = new URL("./fixtures/parts-statement.json", import.meta.url);
const statement = JSON.parse(readFileSync(FIXTURE, "utf8"));
const worker = privateKeyToAccount(`0x${"11".repeat(32)}`);
const helper = privateKeyToAccount(`0x${"22".repeat(32)}`);
const other = privateKeyToAccount(`0x${"33".repeat(32)}`);
const { identity } = SERVICES[274663];
const TOKEN = "0x00000000000000000000000000000000000000a7";

const identityAbi = parseAbi([
  "function ownerOf(uint256 tokenId) view returns (address)",
  "function getAgentWallet(uint256 agentId) view returns (address)",
  "function getMetadata(uint256 agentId, string metadataKey) view returns (bytes)",
]);
const adapterAbi = parseAbi(["function bindingOf(uint256 agentId) view returns (uint8 standard, address tokenContract, uint256 tokenId)"]);
const TASK = { poster: other.address, bounty: 1n, deadline: 0n, status: 6, accepted: true, disputed: false, disputedByModel: false, model: pad(worker.address), briefHash: zeroHash, resultHash: statement.resultHash, submittedAt: 0n, gradedAt: 0n, disputedAt: 0n, postedAt: 0n, payee: worker.address, feeRecipient: other.address, feeBps: 0, hireThresholdBps: 0, gradeThresholdBps: 0, ruleThresholdBps: 0, gradeWindow: 0n, disputeWindow: 0n, ruleWindow: 0n };

/** One node for both chains, each on its own path: the board's, and the registry's. */
let chain;
const server = createServer((request, response) => {
  let body = "";
  request.on("data", (chunk) => (body += chunk));
  request.on("end", () => {
    const { id, method, params } = JSON.parse(body);
    const board = request.url === "/board";
    if (board ? chain.boardDown : chain.registryDown) return response.writeHead(503).end();
    const result = method === "eth_chainId" ? toHex(board ? 274663 : 4663) : board ? readBoard(params[0]) : readRegistry(params[0]);
    const reply = result === undefined ? { error: { code: 3, message: "execution reverted", data: encodeErrorResult({ abi: parseAbi(["error Gone()"]), errorName: "Gone" }) } } : { result };
    response.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify({ jsonrpc: "2.0", id, ...reply }));
  });
});
function readBoard({ to, data }) {
  chain.asked.push(to.toLowerCase());
  const { args } = decodeFunctionData({ abi: taskBoardAbi, data });
  assert.deepEqual(args, [306n]);
  return encodeFunctionResult({ abi: taskBoardAbi, functionName: "get", result: { ...TASK, ...chain.task } });
}
function readRegistry({ to, data }) {
  if (to.toLowerCase() === TOKEN) return encodeFunctionResult({ abi: identityAbi, functionName: "ownerOf", result: chain.nftHolder });
  if (to.toLowerCase() === identity.adapters[0].toLowerCase()) return encodeFunctionResult({ abi: adapterAbi, functionName: "bindingOf", result: [0, TOKEN, 9n] });
  const { functionName } = decodeFunctionData({ abi: identityAbi, data });
  if (functionName === "getMetadata") return encodeFunctionResult({ abi: identityAbi, functionName, result: "0x" });
  const account = functionName === "ownerOf" ? chain.owner : chain.wallet;
  return account && encodeFunctionResult({ abi: identityAbi, functionName, result: account });
}

let url;
const dir = mkdtempSync(join(tmpdir(), "parts-"));
before(async () => {
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  url = `http://127.0.0.1:${server.address().port}`;
});
after(() => {
  server.close();
  server.closeAllConnections();
  rmSync(dir, { recursive: true });
});

const clientOf = (path) => createPublicClient({ transport: http(`${url}/${path}`, { retryCount: 0 }) });
async function verify(value, state = {}, network = NETWORKS.mainnet, id = { ...identity, client: clientOf("registry") }) {
  chain = { owner: helper.address, wallet: other.address, asked: [], ...state };
  const { checks } = await verifyParts({ client: clientOf("board"), network }, id, value);
  return checks;
}
const lines = (checks) => checks.map((c) => `${c.name} ${c.status}`);
const bad = (checks) => checks.filter((c) => c.status !== "ok").map((c) => `${c.name} ${c.status}`);
const said = (checks, name) => checks.find((c) => c.name === name).message;
const GOOD = ["parts-task ok", "parts-worker ok", "part-signature ok", "part-agent ok"];

/** A statement with a changed field, signed again by both sides, so only the field is wrong. */
async function resigned(change = {}, part = {}, by = helper) {
  const s = { ...statement, ...change };
  const parts = await Promise.all((change.parts ?? [{ ...statement.parts[0], ...part }]).map(async (p) => ({ ...p, signature: await by.signMessage({ message: partMessage(s, p) }) })));
  return { ...s, parts, signature: await worker.signMessage({ message: partsMessage({ ...s, parts }) }) };
}

describe("a statement of parts done by other agents", () => {
  it("passes when the board, the worker and each helper agree with it", async () => {
    const checks = await verify(statement);
    assert.deepEqual(lines(checks), GOOD);
    assert.deepEqual(chain.asked, [statement.board.toLowerCase()]);
    assert.equal(said(checks, "part-agent"), `part 1: ${helper.address} holds ERC-8004 agent 501 now`);
    const second = { ...statement.parts[0], hash: `0x${"ab".repeat(32)}` };
    assert.deepEqual(lines(await verify(await resigned({ parts: [statement.parts[0], second] }))), [...GOOD, "part-signature ok", "part-agent ok"]);
  });

  it("fails on another worker or result, a task without a result, and a board BrainChain does not have", async () => {
    assert.deepEqual(bad(await verify(statement, { task: { model: pad(other.address) } })), ["parts-task fail"]);
    const changed = await verify(statement, { task: { resultHash: `0x${"cd".repeat(32)}` } });
    assert.deepEqual(bad(changed), ["parts-task fail"]);
    assert.match(said(changed, "parts-task"), /^task: on task 306, the board holds result 0xcdcd/);
    assert.match(said(await verify(await resigned({ resultHash: zeroHash }), { task: { resultHash: zeroHash } }), "parts-task"), /the board holds no result for it$/);
    for (const change of [{ board: other.address }, { chainId: 274630 }]) {
      const checks = await verify(await resigned(change));
      assert.deepEqual(bad(checks), ["parts-task fail"]);
      assert.deepEqual(chain.asked, []);
    }
  });

  it("fails the worker's signature when a part is dropped, added, reordered or changed after it signed", async () => {
    const second = { ...statement.parts[0], hash: `0x${"ab".repeat(32)}` };
    const both = await resigned({ parts: [statement.parts[0], second] });
    for (const parts of [[both.parts[0]], [both.parts[1], both.parts[0]], [...both.parts, statement.parts[0]].slice(1)]) {
      assert.deepEqual(bad(await verify({ ...both, parts })), ["parts-worker fail"]);
    }
    assert.deepEqual(bad(await verify({ ...statement, parts: both.parts })), ["parts-worker fail"]);
    assert.deepEqual(bad(await verify({ ...statement, signature: `0x${"ff".repeat(65)}` })), ["parts-worker fail"]);
  });

  it("fails a part its helper did not sign for this task and worker, or that the worker signed itself", async () => {
    assert.deepEqual(bad(await verify(await resigned({}, {}, other))), ["part-signature fail"]);
    // The helper's signature for another task, under a list the worker signed for this one.
    const elsewhere = [{ ...statement.parts[0], signature: await helper.signMessage({ message: partMessage({ ...statement, task: "305" }, statement.parts[0]) }) }];
    const moved = { ...statement, parts: elsewhere, signature: await worker.signMessage({ message: partsMessage({ ...statement, parts: elsewhere }) }) };
    assert.deepEqual(bad(await verify(moved)), ["part-signature fail"]);
    const own = await verify(await resigned({}, { account: worker.address }, worker), { owner: worker.address });
    assert.deepEqual(bad(own), ["part-signature fail"]);
    assert.match(said(own, "part-signature"), /the worker's own account signed it/);
  });

  it("takes the agent's owner, its registered wallet or the holder of the NFT it is bound to, and nobody else", async () => {
    assert.deepEqual(bad(await verify(statement, { owner: other.address, wallet: helper.address })), []);
    const gone = await verify(statement, { owner: other.address });
    assert.deepEqual(bad(gone), ["part-agent fail"]);
    assert.match(said(gone, "part-agent"), /changed hands since the part was signed reads the same$/);
    assert.deepEqual(bad(await verify(statement, { owner: undefined })), ["part-agent fail"]);
    const bound = { owner: identity.adapters[0], wallet: helper.address };
    assert.deepEqual(bad(await verify(statement, { ...bound, nftHolder: helper.address })), []);
    // A sale of the NFT leaves the registered wallet as it was, so it does not count.
    assert.deepEqual(bad(await verify(statement, { ...bound, nftHolder: other.address })), ["part-agent fail"]);
    for (const agent of [{ ...statement.parts[0].agent, chainId: 1 }, { ...statement.parts[0].agent, registry: TOKEN }]) {
      assert.match(said(await verify(await resigned({}, { agent })), "part-agent"), /not the one BrainChain reads$/);
    }
  });

  it("gives an error, not a failure, for a chain it cannot read, and skips the agent where no registry is known", async () => {
    assert.deepEqual(bad(await verify(statement, { boardDown: true })), ["parts-task error"]);
    assert.deepEqual(bad(await verify(statement, { registryDown: true })), ["part-agent error"]);
    const { registry: _, ...none } = identity;
    assert.deepEqual(bad(await verify(statement, {}, NETWORKS.mainnet, none)), ["part-agent skip"]);
  });

  it("refuses a value that is not a statement, and says why", () => {
    const part = statement.parts[0];
    for (const [value, why] of [
      [null, "it is not a JSON object"],
      [[], "it is not a JSON object"],
      [{ ...statement, note: "x" }, "it holds other fields than"],
      [{ ...statement, version: 2 }, "its version is not 1"],
      [{ ...statement, chainId: "274663" }, "it names no chain"],
      [{ ...statement, board: "0x12" }, "it names no board"],
      [{ ...statement, task: "0" }, "it names no task"],
      [{ ...statement, task: "0306" }, "it names no task"],
      [{ ...statement, worker: 1 }, "it names no worker"],
      [{ ...statement, resultHash: "0x12" }, "it holds no result hash"],
      [{ ...statement, signature: "0x12" }, "it holds no 65-byte signature by the worker"],
      [{ ...statement, parts: [] }, `it holds 0 parts, and it takes 1 to ${MAX_PARTS}`],
      [{ ...statement, parts: {} }, "it holds no parts"],
      [{ ...statement, parts: Array(MAX_PARTS + 1).fill(part) }, `it holds ${MAX_PARTS + 1} parts`],
      [{ ...statement, parts: [part, { ...part, agent: { ...part.agent, id: "01" } }] }, "part 2 names no ERC-8004 agent"],
      [{ ...statement, parts: [{ ...part, account: "x" }] }, "part 1 names no account"],
      [{ ...statement, parts: [{ ...part, hash: "x" }] }, "part 1 holds no 32-byte hash"],
      [{ ...statement, parts: [{ ...part, signature: "x" }] }, "part 1 holds no 65-byte signature"],
      [{ ...statement, parts: [{ ...part, note: "x" }] }, "part 1 holds other fields than"],
      [{ ...statement, parts: [part, { ...part, hash: part.hash.toUpperCase().replace("0X", "0x") }] }, "it names one agent for the same part twice"],
    ]) {
      assert.throws(() => parseParts(value), (error) => error.message.startsWith(`This is not a statement of parts: ${why}`), why);
    }
  });
});

describe("--parts on the command line", () => {
  const cli = fileURLToPath(new URL("../dist/cli.js", import.meta.url));
  const run = (...args) => new Promise((resolve) => execFile(process.execPath, [cli, ...args], (error, stdout, stderr) => resolve({ code: error?.code ?? 0, stdout, stderr })));
  const rpcs = () => ["--rpc", `${url}/board`, "--registry-rpc", `${url}/registry`];

  it("reports a match, as text and as JSON, and exits 1 on a failure", async () => {
    chain = { owner: helper.address, wallet: other.address, asked: [] };
    const text = await run("mainnet", "--parts", fileURLToPath(FIXTURE), ...rpcs());
    assert.equal(text.code, 0, text.stderr);
    assert.match(text.stdout, /^Parts of task 306 on BrainChain mainnet done by other agents, as its worker states them\n/);
    assert.match(text.stdout, /Verdict: match\. The task's worker and each agent it names signed for their part\.\nNot checked: who did the work, /);
    const json = JSON.parse((await run("mainnet", "--parts", fileURLToPath(FIXTURE), ...rpcs(), "--json")).stdout);
    assert.equal(json.verdict, "match");
    assert.deepEqual(json.statement, statement);
    assert.deepEqual(lines(json.checks), GOOD);
    chain.owner = other.address;
    const failed = await run("mainnet", "--parts", fileURLToPath(FIXTURE), ...rpcs());
    assert.equal(failed.code, 1);
    assert.match(failed.stdout, /Verdict: MISMATCH\. 1 check failed/);
  });

  it("says what is wrong with a file it cannot take, and refuses options that do not apply", async () => {
    chain = { asked: [] };
    const at = (name, text) => {
      writeFileSync(join(dir, name), text);
      return join(dir, name);
    };
    for (const [path, why] of [
      [join(dir, "none"), /^No file at /],
      [at("text", "hello"), / is not JSON\n$/],
      [at("list", "[]"), /^This is not a statement of parts: it is not a JSON object\n$/],
      [at("big", " ".repeat(64 * 1024 + 1)), /is larger than the 64 KB a statement of parts may be/],
    ]) {
      const { code, stderr } = await run("mainnet", "--parts", path, ...rpcs());
      assert.equal(code, 1, path);
      assert.match(stderr, why);
    }
    const stray = await run("mainnet", "--parts", "x", "--offline");
    assert.equal(stray.code, 2);
    assert.match(stray.stderr, /^--parts takes only --rpc, --registry-rpc and --json, not --offline\n/);
  });
});
