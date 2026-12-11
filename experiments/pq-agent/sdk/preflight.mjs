import { Interface, ZeroAddress, getAddress, isHexString, keccak256, toQuantity } from "ethers";

const CHAIN_ID = 274630n;
const boardInterface = new Interface([
  "function token() view returns (address)",
  "function paused() view returns (bool)",
  "function config() view returns (uint16 hireThresholdBps, uint16 gradeThresholdBps, uint16 ruleThresholdBps, uint64 minDuration, uint64 maxDuration, uint64 gradeWindow, uint64 disputeWindow, uint64 ruleWindow, uint128 minBounty)",
]);
const configFields = ["hireThresholdBps", "gradeThresholdBps", "ruleThresholdBps", "minDuration", "maxDuration", "gradeWindow", "disputeWindow", "ruleWindow", "minBounty"];
const gasInfoAddress = "0x000000000000000000000000000000000000006C";
const gasInterface = new Interface([
  "function getMaxTxGasLimit() view returns (uint256)",
  "function getMaxBlockGasLimit() view returns (uint64)",
]);

export class PreflightError extends Error {
  constructor(code, message) {
    super(message);
    this.code = code;
  }
}

function requireValue(condition, code, message) {
  if (!condition) throw new PreflightError(code, message);
}

function quantity(value, label) {
  requireValue(typeof value === "string" && /^0x(?:0|[1-9a-fA-F][0-9a-fA-F]*)$/.test(value), "INVALID_RPC_DATA", `Invalid ${label} in RPC response`);
  return BigInt(value);
}

function address(value, label) {
  let parsed;
  try {
    parsed = getAddress(value);
  } catch {
    throw new PreflightError("INVALID_MANIFEST", `Invalid ${label} address in testnet manifest`);
  }
  requireValue(parsed !== ZeroAddress, "INVALID_MANIFEST", `Invalid ${label} address in testnet manifest`);
  return parsed;
}

function blockSnapshot(block) {
  requireValue(block && isHexString(block.hash, 32), "INVALID_BLOCK", "RPC did not return a mined block with a hash");
  const number = quantity(block.number, "block number");
  const timestamp = quantity(block.timestamp, "block timestamp");
  const gasLimit = quantity(block.gasLimit, "block gas limit");
  requireValue(timestamp > 0n && gasLimit > 0n, "INVALID_BLOCK", "Block timestamp and gas limit must be positive");
  return { number, hash: block.hash, timestamp, gasLimit };
}

function validConfig(config) {
  const thresholds = [config.hireThresholdBps, config.gradeThresholdBps, config.ruleThresholdBps];
  const windows = [config.gradeWindow, config.disputeWindow, config.ruleWindow];
  return thresholds.every((value) => value <= 10_000n)
    && config.minDuration > 0n && config.minDuration < config.maxDuration && config.maxDuration <= 2_592_000n
    && windows.every((value) => value > 0n && value <= 604_800n) && config.minBounty > 0n;
}

export async function checkTestnet(provider, deployment, options = {}) {
  const nowSeconds = options.nowSeconds ?? Math.floor(Date.now() / 1000);
  const maxBlockAgeSeconds = options.maxBlockAgeSeconds ?? 300;
  requireValue(Number.isSafeInteger(nowSeconds) && nowSeconds > 0, "INVALID_OPTIONS", "Invalid current time");
  requireValue(Number.isSafeInteger(maxBlockAgeSeconds) && maxBlockAgeSeconds > 0 && maxBlockAgeSeconds <= 3600,
    "INVALID_OPTIONS", "Maximum block age must be between 1 and 3600 seconds");
  requireValue(String(deployment?.chainId) === CHAIN_ID.toString(), "INVALID_MANIFEST", "Manifest must target BrainChain testnet 274630");
  const board = address(deployment.contracts?.TaskBoard, "TaskBoard");
  const token = address(deployment.contracts?.TestUSDG, "TestUSDG");
  requireValue(board !== token, "INVALID_MANIFEST", "TaskBoard and token must be distinct contracts");

  async function rpc(method, params) {
    try {
      return await provider.send(method, params);
    } catch {
      throw new PreflightError("RPC_READ_FAILED", `Read-only RPC request failed: ${method}`);
    }
  }

  const chainId = quantity(await rpc("eth_chainId", []), "chain ID");
  requireValue(chainId === CHAIN_ID, "WRONG_CHAIN", "RPC is not BrainChain testnet 274630");
  const block = blockSnapshot(await rpc("eth_getBlockByNumber", ["latest", false]));
  const blockTag = toQuantity(block.number);
  const [boardCode, tokenCode] = await Promise.all([
    rpc("eth_getCode", [board, blockTag]), rpc("eth_getCode", [token, blockTag]),
  ]);
  for (const [label, code] of [["TaskBoard", boardCode], ["TestUSDG", tokenCode]]) {
    requireValue(isHexString(code) && code.length > 2 && code.length % 2 === 0, "MISSING_CODE", `${label} has no valid runtime bytecode at the pinned block`);
  }
  async function read(name) {
    const result = await rpc("eth_call", [{ to: board, data: boardInterface.encodeFunctionData(name) }, blockTag]);
    try {
      return boardInterface.decodeFunctionResult(name, result);
    } catch {
      throw new PreflightError("INVALID_CONTRACT_DATA", `TaskBoard ${name} returned invalid data`);
    }
  }
  const [boardToken, paused, rawConfig] = await Promise.all([read("token"), read("paused"), read("config")]);
  requireValue(getAddress(boardToken[0]) === token, "TOKEN_MISMATCH", "TaskBoard token differs from the pinned testnet manifest");
  const config = Object.fromEntries(configFields.map((field, index) => [field, rawConfig[index]]));
  requireValue(validConfig(config), "INVALID_CONFIG", "TaskBoard configuration is outside the pinned contract's supported bounds");

  async function gasLimit(name) {
    try {
      const result = await rpc("eth_call", [{ to: gasInfoAddress, data: gasInterface.encodeFunctionData(name) }, blockTag]);
      const limit = gasInterface.decodeFunctionResult(name, result)[0];
      return limit > 0n ? limit.toString() : null;
    } catch {
      // Older ArbOS versions may not expose these optional diagnostics.
      return null;
    }
  }
  const [maxTransactionGas, maxBlockGas] = await Promise.all([gasLimit("getMaxTxGasLimit"), gasLimit("getMaxBlockGasLimit")]);
  const [canonical, finalChainId] = await Promise.all([
    rpc("eth_getBlockByNumber", [blockTag, false]), rpc("eth_chainId", []),
  ]);
  requireValue(quantity(finalChainId, "chain ID") === chainId, "WRONG_CHAIN", "RPC chain changed during the preflight");
  requireValue(canonical?.hash?.toLowerCase() === block.hash.toLowerCase(), "BLOCK_CHANGED", "Pinned block changed during the preflight; repeat the check");

  const age = BigInt(nowSeconds) - block.timestamp;
  const blockers = [];
  const warnings = [];
  if (paused[0]) blockers.push("TaskBoard is paused at the pinned block.");
  if (age > BigInt(maxBlockAgeSeconds)) warnings.push(`Latest block is older than ${maxBlockAgeSeconds} seconds. Idle Nitro chains wait for transactions; age alone does not establish a stalled sequencer.`);
  if (age < -30n) blockers.push("Latest block timestamp is more than 30 seconds ahead of the checking clock.");
  if (maxTransactionGas === null || maxBlockGas === null) warnings.push("ArbGasInfo limits are unavailable; the RPC block gasLimit is not an executable transaction limit.");
  return {
    result: blockers.length ? "blocked" : "ready",
    scope: "Read-only configuration snapshot for the PQ account testnet experiment; no transaction was sent.",
    liveness: "unproven",
    chainId: chainId.toString(),
    recordedAt: new Date(nowSeconds * 1000).toISOString(),
    block: Object.fromEntries(Object.entries({ ...block, ageSeconds: age }).map(([key, value]) => [key, typeof value === "bigint" ? value.toString() : value])),
    board: { address: board, runtimeCodeHash: keccak256(boardCode), paused: paused[0], config: Object.fromEntries(Object.entries(config).map(([key, value]) => [key, value.toString()])) },
    token: { address: token, runtimeCodeHash: keccak256(tokenCode) },
    gasLimits: { source: "ArbGasInfo", address: gasInfoAddress, maxTransactionGas, maxBlockGas },
    blockers,
    warnings,
    limitations: [
      "Runtime hashes are observations, not an independently verified source-to-bytecode identity or an audit.",
      "No PQ verifier or account was deployed or exercised; actual chain-specific gas, data fees and transaction acceptance remain unmeasured.",
      "Block gasLimit is a fixed Nitro RPC field; ArbGasInfo limits are separate observations and do not replace exact transaction estimates.",
      "This snapshot does not test relayer funding, token funding, key custody, backup recovery, worker acceptance or settlement.",
      "A single RPC endpoint is trusted for this snapshot; passing it does not prove network availability or parent-chain security.",
    ],
    sources: [
      "https://github.com/OffchainLabs/nitro/blob/v3.11.5/execution/gethexec/sequencer.go#L1234-L1261",
      "https://github.com/OffchainLabs/nitro-precompile-interfaces/blob/main/ArbGasInfo.sol",
    ],
  };
}
