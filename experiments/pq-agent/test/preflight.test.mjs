import assert from "node:assert/strict";
import test from "node:test";
import { AbiCoder, id, keccak256, toQuantity } from "ethers";
import { checkTestnet, PreflightError } from "../sdk/preflight.mjs";

const nowSeconds = 1_796_515_200;
const deployment = {
  chainId: 274630,
  contracts: { TaskBoard: "0x0000000000000000000000000000000000000001", TestUSDG: "0x0000000000000000000000000000000000000002" },
};
const coder = AbiCoder.defaultAbiCoder();
const configTypes = ["uint16", "uint16", "uint16", "uint64", "uint64", "uint64", "uint64", "uint64", "uint128"];

function fixture() {
  const state = {
    chainId: toQuantity(deployment.chainId),
    block: { number: "0x123", hash: id("canonical block"), timestamp: toQuantity(nowSeconds - 2), gasLimit: "0x1c9c380" },
    token: deployment.contracts.TestUSDG,
    paused: false,
    config: [8000n, 8000n, 8000n, 60n, 604800n, 300n, 300n, 300n, 1000000n],
    boardCode: "0x60006000f3", tokenCode: "0x60016000f3",
    calls: [],
  };
  const provider = {
    async send(method, params) {
      state.calls.push({ method, params });
      if (state.failure) throw new Error(state.failure);
      if (method === "eth_chainId") {
        const repeated = state.calls.filter((call) => call.method === method).length > 1;
        return repeated ? state.finalChainId ?? state.chainId : state.chainId;
      }
      if (method === "eth_getBlockByNumber") {
        assert.deepEqual(params, [params[0] === "latest" ? "latest" : state.block.number, false]);
        return params[0] === "latest" ? state.block : { ...state.block, hash: state.canonicalHash ?? state.block.hash };
      }
      if (method === "eth_getCode") {
        assert.equal(params[1], state.block.number);
        assert([deployment.contracts.TaskBoard, deployment.contracts.TestUSDG].includes(params[0]));
        return params[0] === deployment.contracts.TaskBoard ? state.boardCode : state.tokenCode;
      }
      if (method === "eth_call") {
        assert.equal(params[1], state.block.number);
        if (params[0].to.toLowerCase() === "0x000000000000000000000000000000000000006c") {
          if (state.gasInfoUnavailable) throw new Error("unsupported method");
          assert([id("getMaxTxGasLimit()").slice(0, 10), id("getMaxBlockGasLimit()").slice(0, 10)].includes(params[0].data));
          return coder.encode(["uint256"], [32000000n]);
        }
        assert.equal(params[0].to, deployment.contracts.TaskBoard);
        if (state.contractData) return state.contractData;
        switch (params[0].data) {
          case id("token()").slice(0, 10): return coder.encode(["address"], [state.token]);
          case id("paused()").slice(0, 10): return coder.encode(["bool"], [state.paused]);
          case id("config()").slice(0, 10): return coder.encode(configTypes, state.config);
          default: assert.fail("Unexpected contract call");
        }
      }
      assert.fail(`Unexpected RPC method: ${method}`);
    },
  };
  return { state, run: (manifest = deployment, options = {}) => checkTestnet(provider, manifest, { nowSeconds, ...options }) };
}

function code(expected) {
  return (error) => error instanceof PreflightError && error.code === expected;
}

test("preflight reads a consistent pinned block and reports configuration without claiming deployment", async () => {
  const { state, run } = fixture();
  const report = await run();
  assert.equal(report.result, "ready");
  assert.equal(report.chainId, "274630");
  assert.equal(report.block.number, "291");
  assert.equal(report.block.ageSeconds, "2");
  assert.equal(report.board.runtimeCodeHash, keccak256(state.boardCode));
  assert.equal(report.token.runtimeCodeHash, keccak256(state.tokenCode));
  assert.equal(report.board.config.minBounty, "1000000");
  assert.equal(report.gasLimits.maxTransactionGas, "32000000");
  assert.equal(report.gasLimits.maxBlockGas, "32000000");
  assert.equal(report.liveness, "unproven");
  assert.deepEqual(report.blockers, []);
  assert.deepEqual(report.warnings, []);
  assert(report.limitations.some((limitation) => /gas, data fees.*unmeasured/.test(limitation)));
  assert.equal(state.calls.filter(({ method }) => method === "eth_chainId").length, 2);
  assert.equal(state.calls.filter(({ method }) => method === "eth_getBlockByNumber").length, 2);
});

test("wrong chain stops before contract reads", async () => {
  const { state, run } = fixture();
  state.chainId = "0x1";
  await assert.rejects(run, code("WRONG_CHAIN"));
  assert.deepEqual(state.calls.map(({ method }) => method), ["eth_chainId"]);
});

test("a malformed or non-testnet manifest is rejected before RPC", async () => {
  for (const manifest of [
    { ...deployment, chainId: 1 },
    { ...deployment, contracts: { ...deployment.contracts, TaskBoard: "0x0000000000000000000000000000000000000000" } },
    { ...deployment, contracts: { ...deployment.contracts, TestUSDG: deployment.contracts.TaskBoard } },
  ]) {
    const { state, run } = fixture();
    await assert.rejects(() => run(manifest), code("INVALID_MANIFEST"));
    assert.equal(state.calls.length, 0);
  }
});

test("missing board or token code blocks readiness", async () => {
  for (const field of ["boardCode", "tokenCode"]) {
    const { state, run } = fixture();
    state[field] = "0x";
    await assert.rejects(run, code("MISSING_CODE"));
    assert(!state.calls.some(({ method }) => method === "eth_call"));
  }
});

test("board cannot substitute a token from outside the pinned manifest", async () => {
  const { state, run } = fixture();
  state.token = "0x0000000000000000000000000000000000000003";
  await assert.rejects(run, code("TOKEN_MISMATCH"));
});

test("paused board blocks readiness while an old head only warns", async () => {
  const { state, run } = fixture();
  state.paused = true;
  state.block.timestamp = toQuantity(nowSeconds - 301);
  const report = await run();
  assert.equal(report.result, "blocked");
  assert.equal(report.board.paused, true);
  assert.equal(report.blockers.length, 1);
  assert.match(report.blockers[0], /paused/);
  assert(report.warnings.some((warning) => /Idle Nitro chains/.test(warning)));
});

test("an idle old head passes configuration checks without claiming liveness", async () => {
  const { state, run } = fixture();
  state.block.timestamp = toQuantity(nowSeconds - 3600);
  const report = await run();
  assert.equal(report.result, "ready");
  assert.equal(report.liveness, "unproven");
  assert.equal(report.warnings.length, 1);
  assert.match(report.warnings[0], /age alone does not establish a stalled sequencer/);
  assert.deepEqual(report.blockers, []);
});

test("unavailable gas diagnostics remain explicit without weakening configuration checks", async () => {
  const { state, run } = fixture();
  state.gasInfoUnavailable = true;
  const report = await run();
  assert.equal(report.result, "ready");
  assert.equal(report.gasLimits.maxTransactionGas, null);
  assert.equal(report.gasLimits.maxBlockGas, null);
  assert.match(report.warnings[0], /not an executable transaction limit/);
});

test("a future timestamp also blocks readiness", async () => {
  const { state, run } = fixture();
  state.block.timestamp = toQuantity(nowSeconds + 31);
  const report = await run();
  assert.equal(report.result, "blocked");
  assert.match(report.blockers[0], /ahead/);
});

test("unmined blocks and invalid block data fail closed", async () => {
  for (const patch of [{ hash: null }, { timestamp: "0x0" }, { gasLimit: "0x0" }, { number: "0x01" }]) {
    const { state, run } = fixture();
    Object.assign(state.block, patch);
    await assert.rejects(run, (error) => error instanceof PreflightError && ["INVALID_BLOCK", "INVALID_RPC_DATA"].includes(error.code));
  }
});

test("a changed canonical block invalidates all observations", async () => {
  const { state, run } = fixture();
  state.canonicalHash = id("replacement block");
  await assert.rejects(run, code("BLOCK_CHANGED"));
});

test("an RPC that switches chains during the check cannot produce ready evidence", async () => {
  const { state, run } = fixture();
  state.finalChainId = "0x1";
  await assert.rejects(run, code("WRONG_CHAIN"));
});

test("unsupported contract configuration is rejected", async () => {
  for (const [index, value] of [[0, 10001n], [3, 0n], [4, 60n], [4, 2592001n], [5, 0n], [6, 604801n], [8, 0n]]) {
    const { state, run } = fixture();
    state.config[index] = value;
    await assert.rejects(run, code("INVALID_CONFIG"));
  }
});

test("malformed ABI responses do not pass as a healthy contract", async () => {
  const { state, run } = fixture();
  state.contractData = "0x00";
  await assert.rejects(run, code("INVALID_CONTRACT_DATA"));
});

test("RPC errors do not disclose the endpoint, credentials or response body", async () => {
  const { state, run } = fixture();
  state.failure = "HTTP error https://rpc.invalid/?token=private-access-token";
  await assert.rejects(run, (error) => {
    assert.equal(error.code, "RPC_READ_FAILED");
    assert(!error.message.includes("private-access-token"));
    assert(!error.cause);
    return true;
  });
});

test("unbounded age settings cannot suppress a stale snapshot warning", async () => {
  const { state, run } = fixture();
  await assert.rejects(() => run(deployment, { maxBlockAgeSeconds: 86400 }), code("INVALID_OPTIONS"));
  assert.equal(state.calls.length, 0);
});
