import assert from "node:assert/strict";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { isDeepStrictEqual, parseArgs } from "node:util";
import { gunzipSync } from "node:zlib";
import { Contract, Transaction, ZeroAddress, concat, getAddress, getBytes, id, keccak256, toBeHex, toQuantity } from "ethers";
import { ROOT, build, dependencyRecord, normalizedRuntime, sourceRecord } from "../build.mjs";
import { ANVIL_SHA256, GAS_PRICE, createChain, frames, json, pinnedBinary, refuseExisting, sha256, startNode } from "../lib/local.mjs";
import { SUITE_ID } from "../sdk/intents.mjs";

const CHAIN = 31337n;
const GENESIS = Date.parse("2026-12-07T12:00:00Z") / 1000;
const UNIT = 1_000_000n;
const REPORT = "6db40550842bbdae9d006ba53a9d475005a9b633a5def81de6e9ac7678796687";
const SHA256_ACCOUNT = toBeHex(2, 20);
// The pinned TaskBoard stores _tasks at slot 10. postedAt occupies the top 64 bits of word 5.
const POSTED_AT = toBeHex(BigInt(keccak256(concat([toBeHex(1, 32), toBeHex(10, 32)]))) + 5n, 32);

async function pinnedJSON(path, digest) {
  const data = await readFile(path);
  assert.equal(sha256(data), digest, "Unexpected input hash for " + path);
  return JSON.parse(data);
}

async function deployFixture(provider, chain, bound, runtimes) {
  const { relayer } = chain;
  assert.equal(relayer, bound.relayer.address);
  assert.deepEqual(await sourceRecord(), bound.provenance.sources);
  assert.deepEqual(await dependencyRecord(), bound.provenance.installedDependencies);
  const artifacts = await build();
  async function deploy(name, args) {
    const artifact = artifacts.find(c => c.name === name);
    const data = artifact.bytecode + artifact.iface.encodeDeploy(args).slice(2);
    const { receipt } = await chain.send("deploy " + name, null, data);
    const address = getAddress(receipt.contractAddress);
    const code = await provider.getCode(address);
    assert.equal(normalizedRuntime(code, artifact.immutableReferences), normalizedRuntime(artifact.runtime, artifact.immutableReferences));
    if (runtimes[name]) {
      const bytes = getBytes(code);
      assert.deepEqual({ address, bytes: bytes.length, sha256: sha256(bytes), keccak256: keccak256(bytes) }, runtimes[name]);
    }
    return new Contract(address, artifact.iface, provider);
  }
  const calibration = await chain.send("calibrate", ZeroAddress, "0x" + "ab".repeat(1024), { gasLimit: 100_000n });
  assert.equal(calibration.evidence.gasUsed, 37_384);
  const token = await deploy("RehearsalToken", []);
  const decisions = await deploy("DecisionLog", [relayer, relayer]);
  const models = await deploy("ModelRegistry", [relayer]);
  const board = await deploy("TaskBoard", [token.target, decisions.target, models.target, ZeroAddress,
    relayer, relayer, [8000, 8000, 8000, 60, 604800, 300, 300, 300, UNIT]]);
  const verifier = await deploy("SlhDsaSha2192sCapped", []);
  const account = await deploy("SlhAgentAccount", [verifier.target, board.target, SUITE_ID, keccak256(bound.keys.owner)]);
  assert.equal(await account.VERIFIER_RUNTIME_HASH(), runtimes.SlhDsaSha2192sCapped.keccak256);
  assert.equal(await verifier.MAX_CHAIN_STEPS(), 3300n);
  await chain.send("fund", token.target, token.interface.encodeFunctionData("mint", [account.target, 100n * UNIT]));
  return { account: account.target, board: board.target.toLowerCase(), verifier: verifier.target, token };
}

async function snapshot(provider, chain) {
  const id = await provider.send("evm_snapshot", []);
  const state = { ...chain.state }, length = chain.transactions.length;
  return async () => {
    assert.equal(await provider.send("evm_revert", [id]), true);
    Object.assign(chain.state, state);
    chain.transactions.length = length;
  };
}

async function accounts(provider) {
  const dump = await provider.send("anvil_dumpState", []);
  return JSON.parse(gunzipSync(getBytes(dump))).accounts;
}

function charge(before, relayer, gasUsed) {
  const key = relayer.toLowerCase();
  const sender = before[key];
  const balance = toQuantity(BigInt(sender.balance) - BigInt(gasUsed) * GAS_PRICE);
  return { ...before, [key]: { ...sender, balance, nonce: sender.nonce + 1 } };
}

function checkRollback(before, after, relayer, gasUsed) {
  const expected = charge(before, relayer, gasUsed);
  // Anvil may materialize the SHA-256 precompile on first touch, even when the call reverts.
  const added = !before[SHA256_ACCOUNT] && !!after[SHA256_ACCOUNT];
  if (added) expected[SHA256_ACCOUNT] = { balance: "0x0", nonce: 0, code: "0x", storage: {} };
  assert(isDeepStrictEqual(after, expected), "Failed action changed application state");
  return added;
}

function checkRetry(direct, retry, relayer, failGasUsed, board, reference) {
  const expected = charge(direct, relayer, failGasUsed);
  if (reference.method === "postTask") {
    const time = BigInt(reference.outcome.timestamp);
    const storage = { ...direct[board].storage };
    assert.equal(storage[POSTED_AT], toBeHex(time << 192n, 32));
    storage[POSTED_AT] = toBeHex((time + 1n) << 192n, 32);
    expected[board] = { ...direct[board], storage };
  }
  assert(isDeepStrictEqual(retry, expected), "Retry and direct success produced different application state");
}

function checkSuccess(trace, data, outcome) {
  assert.equal(trace.input, data);
  assert.equal(trace.output ?? "0x", outcome.returnData);
  // Forwarded gas changes with the outer limit. Keep the same normalization as gas-replay.mjs.
  const calls = frames(trace).map(({ depth, frame: f }) => {
    assert(!f.error);
    return [depth, f.type, f.from, f.to, f.value, f.input, f.output, f.gasUsed];
  });
  assert.equal(calls.length, outcome.frameCount);
  assert.equal(sha256(json(calls)), outcome.callTraceSha256);
}

function checkFailure(trace, data, { account, board, verifier, token }, boundary) {
  assert.equal(trace.input, data);
  const failures = frames(trace).filter(({ frame }) => frame.error);
  if (boundary.method !== "postTask") {
    assert.equal(boundary.binding, "forwarding");
    assert.equal(boundary.fault.depth, 1);
    assert.equal(trace.error, "execution reverted");
    assert.equal(failures.length, 2);
    const { frame, depth } = failures[1];
    assert.equal(depth, 1);
    assert.equal(getAddress(frame.to), verifier);
    assert.equal(frame.error, "out of gas");
    return;
  }
  assert.equal(boundary.binding, "SSTORE");
  assert.equal(boundary.fault.depth, 0);
  assert.equal(boundary.fault.op, "SSTORE");
  assert.equal(boundary.fault.gas, 2300);
  assert.equal(trace.error, "out of gas: not enough gas for reentrancy sentry");
  assert.equal(failures.length, 1);
  const posts = trace.calls.filter(c => c.to.toLowerCase() === board);
  assert.equal(posts.length, 1);
  const [post] = posts;
  assert.equal(post.type, "CALL");
  assert.equal(post.output, toBeHex(1, 32));
  // The token reads on either side of transferFrom witness the temporary escrow before rollback.
  const amount = 5n * UNIT;
  assert.equal(boundary.fault.escrowBeforeRollback, Number(amount));
  const balance = token.interface.encodeFunctionData("balanceOf", [board]);
  const transfer = token.interface.encodeFunctionData("transferFrom", [account, board, amount]);
  assert.deepEqual(post.calls.map(c => [c.type, getAddress(c.to), c.input, c.output]), [
    ["STATICCALL", token.target, balance, toBeHex(0, 32)],
    ["CALL", token.target, transfer, toBeHex(1, 32)],
    ["STATICCALL", token.target, balance, toBeHex(amount, 32)],
  ]);
}

async function checkPair(provider, chain, contracts, reference, fixture, boundary) {
  const { account, board } = contracts;
  const { digest, method, uriBytes, outcome } = reference;
  const { limit, passHash, failHash, failGasUsed, retryHash, duplicateHash, duplicateGasUsed } = boundary;
  assert.equal(boundary.digest, digest);
  assert.equal(boundary.method, method);
  assert.equal(boundary.uriBytes ?? null, uriBytes ?? null);
  assert.equal(boundary.gasUsed, outcome.gasUsed);
  assert(Number.isSafeInteger(limit) && limit >= outcome.gasUsed && limit <= 12_000_000);
  const tx = Transaction.from(fixture.raw);
  assert.equal(tx.hash, reference.runs[1].transactionHash);
  assert.equal(tx.gasLimit, 12_000_000n);
  assert.equal(tx.from, chain.relayer);
  assert.equal(tx.to, account);
  assert.equal(tx.nonce, chain.state.nonce);
  assert.equal(keccak256(tx.data), reference.calldataHash);
  const parent = await provider.send("eth_getBlockByNumber", ["latest", false]);
  assert.equal(parent.stateRoot, reference.preStateRoot);

  async function send(gasLimit, expectStatus, hash, gasUsed, previous, offset) {
    // Anvil does not restore the pending base fee on evm_revert.
    await provider.send("anvil_setNextBlockBaseFeePerGas", [toQuantity(GAS_PRICE)]);
    const { receipt, evidence } = await chain.send(method, account, tx.data, { gasLimit: BigInt(gasLimit), expectStatus });
    assert.equal(evidence.transactionHash, hash);
    assert.equal(evidence.gasUsed, gasUsed);
    assert.equal(evidence.blockNumber, outcome.blockNumber + offset);
    assert.equal(evidence.timestamp, outcome.timestamp + offset);
    const block = await provider.send("eth_getBlockByNumber", [receipt.blockNumber, false]);
    assert.equal(block.parentHash, previous.hash);
    for (const key of ["baseFeePerGas", "gasLimit", "miner"]) assert.equal(block[key], fixture.block[key], key);
    assert.equal(evidence.calldata.intrinsicGas, boundary.intrinsic);
    if (expectStatus === 1) {
      const logs = receipt.logs.map(({ address, topics, data }) => ({ address, topics, data }));
      assert.equal(sha256(json(logs)), outcome.logsSha256);
    } else {
      assert.equal(receipt.logs.length, 0);
    }
    return block;
  }

  const restore = await snapshot(provider, chain);
  const before = await accounts(provider);
  const failed = await send(limit - 1, 0, failHash, failGasUsed, parent, 0);
  checkFailure(await chain.trace(failHash), tx.data, contracts, boundary);
  const emptyPrecompileAdded = checkRollback(before, await accounts(provider), chain.relayer, failGasUsed);

  const retry = await send(limit, 1, retryHash, outcome.gasUsed, failed, 1);
  checkSuccess(await chain.trace(retryHash), tx.data, outcome);
  const retryState = await accounts(provider);
  const duplicate = await send(12_000_000, 0, duplicateHash, duplicateGasUsed, retry, 2);
  const duplicateError = { revoke: "GrantRevoked()", revokeAll: "StaleEpoch()" }[method] ?? "BadNonce()";
  assert.equal(boundary.duplicateError, duplicateError);
  const rejected = await chain.trace(duplicateHash);
  assert.equal(rejected.input, tx.data);
  assert.equal(rejected.error, "execution reverted");
  assert.equal(rejected.output, id(duplicateError).slice(0, 10));
  assert.equal(rejected.calls?.length ?? 0, 0);
  assert.equal(checkRollback(retryState, await accounts(provider), chain.relayer, duplicateGasUsed), false);
  await restore();

  const undo = reference.kind === "URI sample" ? await snapshot(provider, chain) : null;
  const passed = await send(limit, 1, passHash, outcome.gasUsed, parent, 0);
  // Anvil derives PREVRANDAO from its parent, whose transactions used other gas limits in the original sweep.
  assert.equal(passed.mixHash, failed.mixHash);
  assert.equal(passed.stateRoot, outcome.stateRoot);
  checkRetry(await accounts(provider), retryState, chain.relayer, failGasUsed, board, reference);
  checkSuccess(await chain.trace(passHash), tx.data, outcome);
  if (undo) await undo();
  return { digest, method, uriBytes, limit, binding: boundary.binding, passHash, passGasUsed: outcome.gasUsed, passStateRoot: passed.stateRoot,
    failHash, failGasUsed, failStateRoot: failed.stateRoot, emptyPrecompileAdded, retryHash, retryStateRoot: retry.stateRoot,
    duplicateHash, duplicateGasUsed, duplicateStateRoot: duplicate.stateRoot, duplicateError };
}

async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: "string", default: "/tmp/brainchain-anvil-1.5.1/anvil" },
    fixture: { type: "string" },
    boundaries: { type: "string" },
    out: { type: "string" },
  } });
  assert(values.fixture && values.boundaries, "Expected --fixture and --boundaries JSON files");
  const scriptSha256 = sha256(await readFile(new URL(import.meta.url)));
  const output = values.out && resolve(values.out);
  if (output) await refuseExisting(output);
  const ref = await pinnedJSON(join(ROOT, "reports/gas-replay.json"), REPORT);
  const bound = await pinnedJSON(join(ROOT, "reports/bound.json"), ref.boundSha256);
  const fixture = await pinnedJSON(values.fixture, ref.fixtureSha256);
  const boundaries = await readFile(values.boundaries);
  const geth = JSON.parse(boundaries);
  assert.equal(geth.version, 1);
  assert.equal(geth.chainId, ref.chainId);
  assert.equal(geth.hardfork, ref.hardfork);
  assert.equal(geth.reportSha256, REPORT);
  assert.equal(geth.fixtureSha256, ref.fixtureSha256);
  const { cases } = geth;
  assert.equal(cases.length, ref.cases.length);
  const anvil = await pinnedBinary(values.anvil, ANVIL_SHA256);
  const temp = await mkdtemp(join(tmpdir(), "brainchain-slh-boundary-"));
  let node;
  try {
    node = await startNode(anvil.path, { chainId: CHAIN, genesis: GENESIS, cwd: temp });
    const { provider } = node;
    const chain = await createChain({ provider, chainId: CHAIN, genesis: GENESIS, relayerLabel: "brainchain.pq-slh-account.bound.v2.relayer" });
    const contracts = await deployFixture(provider, chain, bound, ref.runtimes);
    const pairs = [];
    for (const [i, reference] of ref.cases.entries()) {
      const pair = await checkPair(provider, chain, contracts, reference, fixture.runs[3 * i + 1], cases[i]);
      pairs.push(pair);
      console.log(pair.method, pair.uriBytes ?? "", "passes at", pair.limit, "rolls back at", pair.limit - 1);
    }
    const summary = { intents: pairs.length, executions: 4 * pairs.length, matchingSuccesses: pairs.length,
      verifiedRollbacks: pairs.length, successfulRetries: pairs.length, rejectedDuplicates: pairs.length,
      emptyPrecompileAdditions: pairs.filter(c => c.emptyPrecompileAdded).length,
      escrowRollbacks: pairs.filter(c => c.method === "postTask").length,
      verifierOutOfGas: pairs.filter(c => c.binding === "forwarding").length,
      maxLimit: Math.max(...pairs.map(c => c.limit)),
      maxReceiptGas: Math.max(...pairs.map(c => c.passGasUsed)) };
    assert.equal(summary.maxLimit, geth.summary.peakLimit);
    assert.equal(summary.executions, geth.summary.boundaryTransactions);
    assert.deepEqual({ SSTORE: summary.escrowRollbacks, forwarding: summary.verifierOutOfGas }, geth.summary.binding);
    assert.equal(sha256(await readFile(new URL(import.meta.url))), scriptSha256);
    const report = json({
      version: 1, chainId: CHAIN, hardfork: "cancun", anvilSha256: anvil.sha256,
      scriptSha256, reportSha256: REPORT,
      fixtureSha256: ref.fixtureSha256, boundariesSha256: sha256(boundaries),
      scope: "Local adjacent gas limits, next-block retries and duplicate rejection. Rollbacks check the exact relayer fee and nonce and allow only an empty SHA-256 precompile on first touch. Retry state also accounts for a one-second change in postedAt.",
      summary, cases: pairs,
    });
    if (output) {
      await mkdir(dirname(output), { recursive: true });
      await writeFile(output, report, { flag: "wx" });
    } else {
      assert.equal(report, await readFile(join(ROOT, "reports/anvil-boundary.json"), "utf8"), "Anvil boundary report differs");
    }
    console.log(output ? "Saved" : "Verified", sha256(report), summary);
  } finally {
    await node?.stop();
    await rm(temp, { recursive: true, force: true });
  }
}

main().catch(error => {
  console.error(String(error.stack ?? error).replaceAll(ROOT, "$PQ_SLH_ACCOUNT"));
  process.exitCode = 1;
});
