import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { once } from "node:events";
import { lstat, readFile, realpath } from "node:fs/promises";
import { createServer } from "node:net";
import { setTimeout as delay } from "node:timers/promises";
import { JsonRpcProvider, Transaction, Wallet, getAddress, getBytes, keccak256, parseEther, toQuantity, toUtf8Bytes } from "ethers";

export const GAS_PRICE = 1_000_000_000n;
export const TX_GAS_LIMIT = 12_000_000n;
export const BLOCK_GAS_LIMIT = 30_000_000n;
export const ANVIL_SHA256 = "ecbb4b717269b7d59602dbc3fe73927b7cb29cc56b7a5a3e00d89fef2c91cc18";
export const OPENSSL_SHA256 = "103fc7706cf6646f226d96f29242d81890363499afc730e7ef1fadd64b3a123c";

export const json = value => JSON.stringify(value, (_, v) => typeof v === "bigint" ? v.toString() : v, 2) + "\n";
export const sha256 = data => createHash("sha256").update(data).digest("hex");

/** Calldata size and Cancun intrinsic gas (21,000 + 4 per zero byte + 16 per nonzero byte). */
export function calldataCost(data, create = false) {
  const bytes = getBytes(data);
  const zeros = bytes.filter(byte => byte === 0).length;
  const words = Math.ceil(bytes.length / 32);
  return {
    bytes: bytes.length, zeroBytes: zeros,
    intrinsicGas: 21000 + zeros * 4 + (bytes.length - zeros) * 16 + (create ? 32000 + 2 * words : 0),
  };
}

export async function refuseExisting(path) {
  try { await lstat(path); } catch (error) { if (error.code === "ENOENT") return; throw error; }
  throw new Error("Output already exists; choose a new --out path");
}

export async function pinnedBinary(path, expected) {
  const resolved = await realpath(path);
  const digest = sha256(await readFile(resolved));
  assert.equal(digest, expected, "Unexpected native executable");
  return { path: resolved, sha256: digest };
}

/**
 * Every random input passes through the tape. A live run records each value with its context;
 * a replay returns the retained value and requires the identical context, so a retained run
 * reproduces exactly (same keys, signatures, raw transactions, gas).
 */
export class Tape {
  constructor(retained) {
    this.retained = retained ?? null;
    this.items = [];
  }
  get replaying() { return this.retained !== null; }
  async take(kind, context, make) {
    const index = this.items.length;
    if (this.retained) {
      const old = this.retained[index];
      assert(old, `Retained tape ended at ${index} (${kind})`);
      assert.equal(old.kind, kind, `Tape kind mismatch at ${index}`);
      assert.deepEqual(old.context, JSON.parse(json(context)), `Tape context mismatch at ${index} (${kind})`);
      this.items.push(old);
      return old.value;
    }
    const value = await make();
    this.items.push(JSON.parse(json({ kind, context, value })));
    return value;
  }
  finish() {
    if (this.retained) assert.equal(this.items.length, this.retained.length, "Retained tape has unused entries");
    return this.items;
  }
}

async function freePort() {
  const server = createServer();
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  const { port } = server.address();
  await new Promise(resolve => server.close(resolve));
  return port;
}

/** A nonforked loopback Anvil node with fixed genesis time, Cancun rules and a 30M block limit. */
export async function startNode(anvil, { chainId, genesis, cwd }) {
  const port = await freePort();
  const endpoint = `http://127.0.0.1:${port}`;
  const env = { PATH: process.env.PATH, LANG: "C", LC_ALL: "C" };
  const node = spawn(anvil, ["--host", "127.0.0.1", "--port", String(port), "--chain-id", String(chainId), "--hardfork", "cancun",
    "--timestamp", String(genesis), "--gas-limit", String(BLOCK_GAS_LIMIT), "--base-fee", String(GAS_PRICE), "--gas-price", String(GAS_PRICE),
    "--no-priority-fee", "--accounts", "0", "--silent"], { cwd, env, stdio: "ignore" });
  let spawnError;
  node.on("error", error => { spawnError = error; });
  const stop = async () => {
    if (!node.pid || node.exitCode !== null || node.signalCode !== null) return;
    const exited = once(node, "exit");
    const timer = setTimeout(() => node.kill("SIGKILL"), 3000);
    timer.unref();
    node.kill("SIGTERM");
    try { await exited; } finally { clearTimeout(timer); }
  };
  try {
    let ready = false;
    for (let i = 0; i < 200 && !ready; ++i) {
      if (spawnError) throw spawnError;
      assert.equal(node.exitCode, null, "Anvil exited during startup");
      try {
        const reply = await fetch(endpoint, { method: "POST", headers: { "content-type": "application/json" },
          body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }), signal: AbortSignal.timeout(500) });
        assert.equal(BigInt((await reply.json()).result), BigInt(chainId));
        ready = true;
      } catch (error) {
        if (error.code === "ERR_ASSERTION") throw error;
        await delay(50);
      }
    }
    assert(ready, "Anvil did not become ready");
    const provider = new JsonRpcProvider(endpoint, undefined, { batchMaxCount: 1, cacheTimeout: -1, staticNetwork: true });
    provider.pollingInterval = 50;
    const info = await provider.send("anvil_nodeInfo", []);
    assert.equal(info.hardFork, "Cancun");
    assert.equal(info.environment.chainId, Number(chainId));
    assert.equal(info.forkConfig.forkUrl, null);
    return { provider, stop: async () => { provider.destroy(); await stop(); } };
  } catch (error) {
    await stop();
    throw error;
  }
}

/** A key derived from a public label. It holds value nowhere and is published deliberately. */
export function publicLabelWallet(label) {
  return new Wallet(keccak256(toUtf8Bytes(label)));
}

/**
 * Mines legacy transactions from one relayer whose key is derived from a public label. The account
 * ignores msg.sender, so a published relayer key grants no authority; deterministic RFC 6979 signing
 * also makes every raw transaction reproducible in a replay. Each transaction carries an explicit gas
 * limit (12M unless stated) and gets its own block at a strictly increasing timestamp.
 */
export async function createChain({ provider, chainId, genesis, relayerLabel }) {
  const wallet = publicLabelWallet(relayerLabel);
  const relayer = getAddress(wallet.address);
  await provider.send("anvil_setBalance", [relayer, toQuantity(parseEther("1000"))]);
  const state = { nonce: 0, timestamp: genesis, chainId: BigInt(chainId) };
  const transactions = [];

  async function send(label, to, data, { gasLimit = TX_GAS_LIMIT, expectStatus = 1, signChainId = state.chainId } = {}) {
    const fields = { chainId: signChainId, type: 0, gasPrice: GAS_PRICE, gasLimit, nonce: state.nonce, to, data, value: 0n };
    const raw = await wallet.signTransaction(fields);
    const decoded = Transaction.from(raw);
    assert.equal(decoded.from, relayer);
    assert.equal(decoded.chainId, signChainId);
    assert.equal(decoded.nonce, state.nonce);
    assert.equal(decoded.gasLimit, gasLimit);
    assert.equal(decoded.gasPrice, GAS_PRICE);
    assert.equal(decoded.to, to ? getAddress(to) : null);
    assert.equal(decoded.data, data.toLowerCase());
    assert.equal(decoded.value, 0n);
    await provider.send("evm_setNextBlockTimestamp", [++state.timestamp]);
    const hash = await provider.send("eth_sendRawTransaction", [raw]);
    assert.equal(hash, decoded.hash);
    state.nonce++;
    let receipt;
    for (let i = 0; i < 2000 && !receipt; ++i) {
      receipt = await provider.send("eth_getTransactionReceipt", [hash]);
      if (!receipt) await delay(10);
    }
    assert(receipt, `${label} was not mined`);
    const status = Number(BigInt(receipt.status));
    assert.equal(status, expectStatus, `${label}: status ${status}, expected ${expectStatus}`);
    const block = await provider.send("eth_getBlockByNumber", [receipt.blockNumber, false]);
    assert.equal(block.hash, receipt.blockHash);
    assert.equal(block.transactions.length, 1);
    assert.equal(Number(BigInt(block.timestamp)), state.timestamp);
    const evidence = {
      label, transactionHash: hash, to: to ? getAddress(to) : null, blockNumber: Number(BigInt(receipt.blockNumber)), timestamp: state.timestamp,
      status, gasUsed: Number(BigInt(receipt.gasUsed)), signedGasLimit: Number(gasLimit),
      calldata: calldataCost(data, !to), contractAddress: receipt.contractAddress ? getAddress(receipt.contractAddress) : null,
    };
    transactions.push(evidence);
    return { evidence, receipt };
  }

  async function trace(hash) {
    return provider.send("debug_traceTransaction", [hash, { tracer: "callTracer" }]);
  }

  async function setTime(timestamp) {
    assert(timestamp > state.timestamp);
    state.timestamp = timestamp - 1;
  }

  async function setChainId(next) {
    await provider.send("anvil_setChainId", [Number(next)]);
    assert.equal(BigInt(await provider.send("eth_chainId", [])), BigInt(next));
    state.chainId = BigInt(next);
  }

  return { relayer, state, transactions, send, trace, setTime, setChainId };
}

const lower = value => value?.toLowerCase();

/** Collects every frame in a callTracer result with its depth. */
export function frames(trace) {
  const out = [];
  (function visit(frame, depth) {
    out.push({ frame, depth });
    for (const child of frame.calls ?? []) visit(child, depth + 1);
  })(trace, 0);
  return out;
}

/**
 * Splits receipt gas into intrinsic calldata gas, the verifier frame, the account's direct calls to
 * its target contracts, and the account's own execution (prechecks, hashing, storage, logs, call
 * overhead, minus refunds).
 */
export function breakdown(trace, evidence, { verifier, targets }) {
  const all = frames(trace);
  const verifierFrames = all.filter(({ frame }) => lower(frame.to) === lower(verifier));
  assert(verifierFrames.length <= 1, "Verifier called more than once");
  const direct = all.filter(({ frame, depth }) => depth === 1 && lower(frame.to) !== lower(verifier));
  const targetCalls = direct.map(({ frame }) => {
    const role = Object.entries(targets).find(([, address]) => lower(address) === lower(frame.to))?.[0];
    assert(role, `Unexpected call target ${frame.to}`);
    return { role, type: frame.type, selector: frame.input.slice(0, 10), gasUsed: Number(BigInt(frame.gasUsed)) };
  });
  const verification = verifierFrames[0]?.frame;
  const intrinsic = evidence.calldata.intrinsicGas;
  const execution = evidence.gasUsed - intrinsic;
  const verificationGas = verification ? Number(BigInt(verification.gasUsed)) : 0;
  const targetGas = targetCalls.reduce((sum, call) => sum + call.gasUsed, 0);
  return {
    intrinsicCalldataGas: intrinsic,
    verificationGas,
    verifierForwardedGas: verification ? Number(BigInt(verification.gas)) : 0,
    verifierCalled: Boolean(verification),
    verifierError: verification?.error ?? null,
    targetCallGas: targetGas,
    accountGas: execution - verificationGas - targetGas,
    targetCalls,
  };
}

export function revertData(trace) {
  return trace.output && trace.output !== "0x" ? trace.output : "0x";
}
