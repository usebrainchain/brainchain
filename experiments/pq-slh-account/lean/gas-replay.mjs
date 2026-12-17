import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { gunzipSync } from "node:zlib";
import { Contract, ZeroAddress, getAddress, getBytes, keccak256 } from "ethers";
import { ROOT, build, dependencyRecord, normalizedRuntime, sourceRecord } from "../build.mjs";
import { ANVIL_SHA256, GAS_PRICE, createChain, frames, json, pinnedBinary, publicLabelWallet, refuseExisting, sha256, startNode } from "../lib/local.mjs";
import { SUITE_ID, authTuple, authorizeIntent, briefHashOf, grantTuple, intentDigest, postIntent, revokeAllIntent, revokeIntent, withdrawIntent } from "../sdk/intents.mjs";
import { MAX_CHAIN_STEPS, chainSteps, createSigner, verifySignature } from "../sdk/signer.mjs";

const LABEL = "brainchain.pq-slh-account.bound.v2";
const UNIT = 1_000_000n;
const CHAIN = 31337n;
const GENESIS = Date.parse("2026-12-07T12:00:00Z") / 1000;
const EXPIRY = BigInt(GENESIS + 86_400);
const DEADLINE = BigInt(GENESIS + 3_600);
const REPORT = "reports/gas-replay.json";
const digestOf = value => sha256(json(value));

// The larger of the two terms in each Lean fit calculation, including the calldata allowance.
// postTask uses the two-word upper envelope for every URI here, including shorter ones.
const profiles = {
  authorize: [11_658_873, 16772, "SlhAcct/Authorize.lean", "au_fit"],
  postTask: [11_974_512, 16900, "SlhCallee/Acct.lean", "fit_first_proved_2"],
  withdraw: [11_564_270, 16644, "SlhCallee/Acct.lean", "wd_fit_tok"],
  revoke: [11_568_060, 16612, "SlhAcct/Revoke.lean", "rv_fit"],
  revokeAll: [11_562_957, 16580, "SlhAcct/RevokeAll.lean", "ra_fit"],
};

async function pinnedJSON(path, expected) {
  const bytes = await readFile(join(ROOT, path));
  assert.equal(sha256(bytes), expected, path);
  return JSON.parse(bytes);
}

async function leanRuntime(module) {
  const text = await readFile(join(ROOT, "lean", module, "Code.lean"), "utf8");
  const chunks = text.slice(text.indexOf("def codeChunk0"), text.indexOf("def code :"));
  const bytes = Buffer.from([...chunks.matchAll(/0x([0-9a-f]{2})\b/g)].map(([, b]) => parseInt(b, 16)));
  assert(bytes.length > 0);
  return bytes;
}

async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: "string", default: "/tmp/brainchain-anvil-1.5.1/anvil" },
    out: { type: "string" },
    "fixtures-out": { type: "string" },
  } });
  const output = values.out && resolve(values.out);
  const fixtures = values["fixtures-out"] && resolve(values["fixtures-out"]);
  if (output) await refuseExisting(output);
  if (fixtures) {
    assert.notEqual(fixtures, output);
    await refuseExisting(fixtures);
  }
  const anvil = await pinnedBinary(values.anvil, ANVIL_SHA256);
  const boundHash = "063aa12b7fcf3d30aa6cb30a03ee5b657414c5f7c4109cd39d2dc3b2e22cfba3";
  const bound = await pinnedJSON("reports/bound.json", boundHash);
  const tape = await pinnedJSON("reports/bound-transcript.json", bound.transcript.sha256);
  const inputs = await sourceRecord(), deps = await dependencyRecord();
  assert.deepEqual(inputs, bound.provenance.sources);
  assert.deepEqual(deps, bound.provenance.installedDependencies);
  assert.equal(MAX_CHAIN_STEPS, 3300);
  const terms = {};
  for (const [limit,, path, theorem] of Object.values(profiles)) {
    const bytes = await readFile(join(ROOT, "lean", path));
    const statement = bytes.toString().split("theorem " + theorem + " :")[1]?.split(":= by")[0];
    assert(statement?.includes(String(limit)), theorem);
    terms[path] = sha256(bytes);
  }
  const artifacts = await build();
  const temp = await mkdtemp(join(tmpdir(), "brainchain-slh-limits-"));
  let node, signer;
  try {
    node = await startNode(anvil.path, { chainId: CHAIN, genesis: GENESIS, cwd: temp });
    const { provider } = node;
    const chain = await createChain({ provider, chainId: CHAIN, genesis: GENESIS, relayerLabel: LABEL + ".relayer" });
    const { relayer } = chain;
    assert.equal(relayer, bound.relayer.address);
    const recipient = publicLabelWallet(LABEL + ".recipient").address;
    const ownerHash = keccak256(bound.keys.owner), sessionHash = keccak256(bound.keys.session);
    const runtimes = {};
    async function deploy(name, args, module) {
      const artifact = artifacts.find(c => c.name === name);
      const data = artifact.bytecode + artifact.iface.encodeDeploy(args).slice(2);
      const { receipt } = await chain.send("deploy " + name, null, data);
      const address = getAddress(receipt.contractAddress);
      const code = await provider.getCode(address);
      assert.equal(normalizedRuntime(code, artifact.immutableReferences), normalizedRuntime(artifact.runtime, artifact.immutableReferences));
      if (module) {
        const bytes = await leanRuntime(module);
        assert(bytes.equals(getBytes(code)), name + " differs from Lean runtime");
        runtimes[name] = { address, bytes: bytes.length, sha256: sha256(bytes), keccak256: keccak256(bytes) };
      }
      return new Contract(address, artifact.iface, provider);
    }
    const calibration = await chain.send("calibrate", ZeroAddress, "0x" + "ab".repeat(1024), { gasLimit: 100_000n });
    assert.equal(calibration.evidence.gasUsed, 37_384);
    const token = await deploy("RehearsalToken", [], "SlhTok");
    const decisions = await deploy("DecisionLog", [relayer, relayer]);
    const models = await deploy("ModelRegistry", [relayer]);
    const board = await deploy("TaskBoard", [token.target, decisions.target, models.target, ZeroAddress,
      relayer, relayer, [8000, 8000, 8000, 60, 604800, 300, 300, 300, UNIT]], "SlhBrd");
    const verifier = await deploy("SlhDsaSha2192sCapped", [], "SlhCap");
    const account = await deploy("SlhAgentAccount", [verifier.target, board.target, SUITE_ID, ownerHash], "SlhAcct");
    assert.equal(await account.VERIFIER_RUNTIME_HASH(), runtimes.SlhDsaSha2192sCapped.keccak256);
    assert.equal(await verifier.MAX_CHAIN_STEPS(), 3300n);
    await chain.send("fund", token.target, token.interface.encodeFunctionData("mint", [account.target, 100n * UNIT]));
    const context = { chainId: CHAIN, account: account.target, board: board.target, token: token.target, ownerKeyHash: ownerHash };
    const grant = { suite: SUITE_ID, keyHash: sessionHash, perPostCap: 10n * UNIT, totalCap: 50n * UNIT, validAfter: BigInt(GENESIS), validUntil: EXPIRY };
    const header = nonce => ({ epoch: 0n, nonce, expiry: EXPIRY });
    const authorization = authorizeIntent(context, grant, header(0n));
    const grantId = intentDigest(authorization);
    const cases = [];
    const exportData = { allocs: {}, runs: [] };

    async function captureState(root) {
      if (exportData.allocs[root]) return;
      const dump = await provider.send("anvil_dumpState", []);
      const { accounts } = JSON.parse(gunzipSync(getBytes(dump)));
      assert(accounts[account.target.toLowerCase()]);
      exportData.allocs[root] = accounts;
    }

    async function snapshot() {
      const point = await provider.send("evm_snapshot", []);
      const state = { ...chain.state }, length = chain.transactions.length;
      return async () => {
        assert.equal(await provider.send("evm_revert", [point]), true);
        Object.assign(chain.state, state);
        chain.transactions.length = length;
      };
    }

    async function readState() {
      const [ownerNonce, epoch, delegation, balance, escrow, paid, allowance, count, posted] = await Promise.all([
        account.ownerNonce(), account.authorizationEpoch(), account.delegations(grantId), token.balanceOf(account.target),
        token.balanceOf(board.target), token.balanceOf(recipient), token.allowance(account.target, board.target),
        board.count(), account.posted(1n),
      ]);
      const task = count > 0n ? await board.get(1n) : null;
      return { ownerNonce, epoch, delegation: delegation.toObject(), balance, escrow, paid, allowance, count, posted, task: task?.toObject() ?? null };
    }

    async function run(method, args, intent, { uriBytes, alternate = false } = {}) {
      const digest = intentDigest(intent);
      assert.equal(await account.hashIntent(intent), digest);
      const role = method === "postTask" ? "session" : "owner";
      const publicKey = bound.keys[role];
      const reference = bound.actions.find(row => row.method === method);
      const entry = tape.items.find(item => item.kind === "signature" && item.context.digest === digest && item.context.role === role);
      if (!alternate) assert.equal(reference.digest, digest);
      const signature = alternate ? signer.sign(digest) : entry.value.signature;
      assert(verifySignature(publicKey, digest, signature));
      const steps = chainSteps(publicKey, digest, signature).steps;
      const data = account.interface.encodeFunctionData(method, [...args, authTuple(intent, publicKey, signature)]);
      const [budget, bytes] = profiles[method];
      assert.equal(getBytes(data).length, method === "postTask" ? 16836 + 32 * Math.ceil(uriBytes / 32) : bytes);
      assert(getBytes(data).length <= bytes);
      const before = await readState();
      const parent = await provider.send("eth_getBlockByNumber", ["latest", false]);
      await captureState(parent.stateRoot);
      const runs = [];
      let outcome;
      for (const limit of [15_000_000, 12_000_000, budget]) {
        const undo = limit !== budget || alternate ? await snapshot() : null;
        assert.deepEqual(await readState(), before);
        // Anvil does not restore the pending base fee on evm_revert. Hold the miner's fee constant too.
        await provider.send("anvil_setNextBlockBaseFeePerGas", ["0x" + GAS_PRICE.toString(16)]);
        const { receipt, evidence } = await chain.send(method, account.target, data, { gasLimit: BigInt(limit) });
        const trace = await chain.trace(evidence.transactionHash);
        assert.equal(trace.input, data);
        assert(!trace.error);
        assert.equal(evidence.signedGasLimit, limit);
        assert(evidence.gasUsed < budget);
        const calls = frames(trace);
        const verifications = calls.filter(c => c.frame.to?.toLowerCase() === verifier.target.toLowerCase());
        assert.equal(verifications.length, 1);
        const { frame, depth } = verifications[0];
        assert.equal(depth, 1);
        assert.equal(frame.type, "STATICCALL");
        assert.equal(frame.input, verifier.interface.encodeFunctionData("verifyDigest", [publicKey, signature, digest]));
        assert.equal(verifier.interface.decodeFunctionResult("verifyDigest", frame.output)[0], true);
        assert(Number(BigInt(frame.gasUsed)) <= 11_063_071);
        assert.equal(frame.calls.length, steps + 17);
        assert(frame.calls.every(call => BigInt(call.to) === 2n && call.type === "STATICCALL" && !call.error));
        const normalized = calls.map(({ frame: f, depth }) => {
          assert(!f.error);
          return [depth, f.type, f.from, f.to, f.value, f.input, f.output, f.gasUsed];
        });
        const logs = receipt.logs.map(({ address, topics, data }) => ({ address, topics, data }));
        const after = await readState();
        assert.equal(after.allowance, 0n);
        if (method === "postTask") {
          assert.equal(after.count, 1n);
          assert.equal(after.posted, grantId);
          assert.equal(after.task.poster, account.target);
          assert.equal(after.task.status, 1n);
          assert.equal(after.task.briefHash, args[1][2]);
          assert.equal(after.task.bounty, args[1][0]);
          assert.equal(after.delegation.spent, args[2]);
          assert.equal(after.delegation.nonce, 1n);
          assert.equal(after.escrow, args[1][0]);
          assert.equal(after.balance, before.balance - args[1][0]);
          const posted = logs.filter(l => getAddress(l.address) === board.target).map(l => board.interface.parseLog(l)).find(e => e?.name === "Posted");
          assert.equal(posted.args.briefURI, args[1][3]);
        } else {
          assert.equal(after.ownerNonce, before.ownerNonce + 1n);
          if (method === "authorize") {
            assert.equal(after.delegation.keyHash, sessionHash);
            assert.equal(after.delegation.perPostCap, grant.perPostCap);
            assert.equal(after.delegation.totalCap, grant.totalCap);
          }
          if (method === "withdraw") {
            assert.equal(after.paid, args[1]);
            assert.equal(after.balance, before.balance - args[1]);
          }
          if (method === "revoke") assert.equal(after.delegation.revoked, true);
          if (method === "revokeAll") assert.equal(after.epoch, before.epoch + 1n);
        }
        const block = await provider.send("eth_getBlockByNumber", [receipt.blockNumber, false]);
        assert.equal(block.parentHash, parent.hash);
        assert.equal(BigInt(block.baseFeePerGas), GAS_PRICE);
        assert.match(block.stateRoot, /^0x[0-9a-f]{64}$/);
        assert.notEqual(block.stateRoot, parent.stateRoot);
        await captureState(block.stateRoot);
        const raw = await provider.send("eth_getRawTransactionByHash", [evidence.transactionHash]);
        assert.equal(keccak256(raw), evidence.transactionHash);
        const { number, timestamp, baseFeePerGas, gasLimit, miner, mixHash } = block;
        exportData.runs.push({
          preStateRoot: parent.stateRoot, transactionHash: evidence.transactionHash, raw,
          block: { number, timestamp, baseFeePerGas, gasLimit, miner, mixHash },
          stateRoot: block.stateRoot, gasUsed: evidence.gasUsed, logs,
        });
        const result = { blockNumber: evidence.blockNumber, timestamp: evidence.timestamp, gasUsed: evidence.gasUsed,
          frameCount: calls.length, callTraceSha256: digestOf(normalized), logsSha256: digestOf(logs), stateSha256: digestOf(after),
          stateRoot: block.stateRoot, returnData: trace.output ?? "0x" };
        if (outcome) assert.deepEqual(result, outcome, method + " diverged across gas limits");
        else outcome = result;
        if (!alternate) assert.equal(evidence.gasUsed, reference.success.gasUsed);
        runs.push({ signedGasLimit: evidence.signedGasLimit, transactionHash: evidence.transactionHash,
          verifierForwardedGas: Number(BigInt(frame.gas)), verifierGasUsed: Number(BigInt(frame.gasUsed)), status: evidence.status });
        if (undo) await undo();
      }
      assert.equal(new Set(runs.map(r => r.transactionHash)).size, 3);
      assert.equal(new Set(runs.map(r => r.verifierForwardedGas)).size, 3);
      cases.push({ method, kind: alternate ? "URI sample" : "retained action", uriBytes, digest, chainSteps: steps,
        calldataBytes: getBytes(data).length, calldataHash: keccak256(data), preStateRoot: parent.stateRoot, outcome, runs });
      console.log(method, uriBytes ?? "", outcome.gasUsed, "gas with identical results at all three limits");
    }

    await run("authorize", [grantTuple(grant)], authorization);
    // Reuse the public fixture session key. Deterministic entropy is only for local replay.
    const bytesFor = (label, n) => new Uint8Array(createHash("shake256", { outputLength: n }).update(label).digest());
    let index = 0;
    signer = createSigner(bytesFor(LABEL + ".session", 72), {
      entropy: n => bytesFor("brainchain.local-slh-gas-replay.v1." + index++, n),
    });
    assert.equal(signer.publicKey, bound.keys.session);
    async function post(briefURI, brief, alternate) {
      const t = { bounty: 5n * UNIT, deadline: DEADLINE, briefHash: briefHashOf(brief), briefURI };
      await run("postTask", [grantId, [t.bounty, t.deadline, t.briefHash, t.briefURI], t.bounty],
        postIntent(context, grantId, sessionHash, t, t.bounty, header(0n)),
        { uriBytes: Buffer.byteLength(briefURI), alternate });
    }
    const retainedURI = "urn:brainchain:slh-bound:request:1";
    for (let n = 0; n <= 64; ++n) {
      if (n !== Buffer.byteLength(retainedURI)) await post("u".repeat(n), "gas replay URI " + n, true);
    }
    await post(retainedURI, "bound request 1", false);
    await run("withdraw", [recipient, 10n * UNIT], withdrawIntent(context, recipient, 10n * UNIT, header(1n)));
    await run("revoke", [grantId], revokeIntent(context, grantId, header(2n)));
    await run("revokeAll", [], revokeAllIntent(context, header(3n)));
    const finalState = await readState();
    assert.equal(finalState.ownerNonce, 4n);
    assert.equal(finalState.epoch, 1n);
    assert.equal(finalState.count, 1n);
    assert.equal(finalState.balance, 85n * UNIT);
    assert.equal(finalState.escrow, 5n * UNIT);
    assert.equal(finalState.paid, 10n * UNIT);
    assert.equal(finalState.allowance, 0n);
    assert.equal(finalState.delegation.revoked, true);
    assert.equal(finalState.delegation.spent, 5n * UNIT);
    assert.equal(finalState.delegation.nonce, 1n);
    const posts = cases.filter(c => c.method === "postTask");
    assert.deepEqual(posts.map(c => c.uriBytes).sort((a, b) => a - b), Array.from({ length: 65 }, (_, i) => i));
    assert.equal(new Set(posts.map(c => c.preStateRoot)).size, 1);
    assert.equal(new Set(cases.map(c => c.digest)).size, 69);
    assert.equal(new Set(cases.flatMap(c => c.runs.map(r => r.transactionHash))).size, 207);
    assert.deepEqual(await sourceRecord(), inputs);
    assert.deepEqual(await dependencyRecord(), deps);
    // Anvil iterates hash maps in process-specific order. Preserve array and log order.
    const fixtureJSON = JSON.stringify(exportData, (_, v) =>
      v && typeof v === "object" && !Array.isArray(v)
        ? Object.fromEntries(Object.keys(v).sort().map(key => [key, v[key]]))
        : v) + "\n";
    const report = {
      version: 1, chainId: CHAIN, hardfork: "cancun", baseFeePerGas: GAS_PRICE, anvilSha256: ANVIL_SHA256,
      scope: "Local valid signatures only. Independent first-post branches use one grant. Matching observations do not prove gas sufficiency for every transaction.",
      comparison: "Same signed intent, calldata and starting state at 15M, 12M and the action budget. Call trace omits forwarded gas and retains frame gas used.",
      scriptSha256: sha256(await readFile(new URL(import.meta.url))), fixtureSha256: sha256(fixtureJSON),
      boundSha256: boundHash, transcriptSha256: bound.transcript.sha256, leanSha256: terms, runtimes,
      summary: { intents: cases.length, uriLengths: posts.length, executions: cases.reduce((n, c) => n + c.runs.length, 0),
        maxReceiptGas: Math.max(...cases.map(c => c.outcome.gasUsed)),
        maxVerifierGas: Math.max(...cases.flatMap(c => c.runs.map(r => r.verifierGasUsed))),
        maxChainSteps: Math.max(...cases.map(c => c.chainSteps)) },
      cases, finalState,
    };
    const encoded = json(report);
    if (output) {
      await mkdir(dirname(output), { recursive: true });
      await writeFile(output, encoded, { flag: "wx" });
    } else {
      assert.equal(sha256(encoded), sha256(await readFile(join(ROOT, REPORT))), "gas replay differs from retained report");
    }
    if (fixtures) {
      await mkdir(dirname(fixtures), { recursive: true });
      await writeFile(fixtures, fixtureJSON, { flag: "wx" });
    }
    console.log(output ? "Saved" : "Verified", sha256(encoded), report.summary);
  } finally {
    signer?.destroy();
    await node?.stop();
    await rm(temp, { recursive: true, force: true });
  }
}

main().catch(error => {
  console.error(String(error.stack ?? error).replaceAll(ROOT, "$PQ_SLH_ACCOUNT"));
  process.exitCode = 1;
});
