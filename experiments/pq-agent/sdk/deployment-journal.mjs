import { randomBytes } from "node:crypto";
import { constants } from "node:fs";
import { open, rename, unlink } from "node:fs/promises";
import { basename, dirname, join } from "node:path";
import { Transaction, getAddress, getCreateAddress, isHexString, keccak256, toQuantity } from "ethers";

const VERSION = "brainchain.deployment-journal.v1";
const LOCK_VERSION = "brainchain.deployment-lock.v1";
const CHAIN_ID = 274630n;
const MAX_BYTES = 1024 * 1024;
const MAX_COST = 10n ** 16n;
const identityFields = ["chainId", "relayer", "ownerKeyHash", "board", "token", "sourceHash", "sourceRevision", "profileHash"];

function require(condition, message) {
  if (!condition) throw new Error(message);
}

function fields(value, required, optional = []) {
  require(value && typeof value === "object" && !Array.isArray(value)
    && required.every((key) => Object.hasOwn(value, key))
    && Object.keys(value).every((key) => required.includes(key) || optional.includes(key)), "Unexpected journal fields");
}

function canonical(value) {
  if (Array.isArray(value)) return value.map(canonical);
  if (value && typeof value === "object") return Object.fromEntries(Object.keys(value).sort().map((key) => [key, canonical(value[key])]));
  return value;
}

function same(left, right) {
  return JSON.stringify(canonical(left)) === JSON.stringify(canonical(right));
}

function address(value) {
  const result = getAddress(value);
  require(result !== "0x0000000000000000000000000000000000000000", "Zero address is not allowed");
  return result;
}

function hash(value) {
  require(isHexString(value, 32), "Expected a 32-byte hash");
  return value.toLowerCase();
}

function identity(value) {
  fields(value, identityFields);
  require(value.chainId === CHAIN_ID.toString(), "Only BrainChain testnet is allowed");
  require(typeof value.sourceHash === "string" && /^[0-9a-f]{64}$/.test(value.sourceHash), "Invalid source hash");
  require(typeof value.sourceRevision === "string" && /^[0-9a-f]{40}$/.test(value.sourceRevision), "Invalid source revision");
  return {
    chainId: value.chainId, relayer: address(value.relayer), ownerKeyHash: hash(value.ownerKeyHash),
    board: address(value.board), token: address(value.token), sourceHash: value.sourceHash,
    sourceRevision: value.sourceRevision, profileHash: hash(value.profileHash),
  };
}

function limits(value) {
  fields(value, ["maxGasLimit", "maxFeePerGas", "maxTotalCost"]);
  const result = {};
  for (const key of Object.keys(value)) {
    require(["bigint", "string"].includes(typeof value[key]) && /^[1-9][0-9]*$/.test(String(value[key])), `Invalid ${key}`);
    result[key] = String(value[key]);
  }
  require(BigInt(result.maxTotalCost) <= MAX_COST, "Deployment budget cannot exceed 0.01 test ETH");
  return result;
}

function request(tx) {
  require(tx.isSigned() && (tx.type === 0 || tx.type === 2), "Only signed legacy or EIP-1559 transactions are supported");
  require(tx.chainId === CHAIN_ID && tx.value === 0n && tx.gasLimit > 0n, "Invalid journal transaction chain, value or gas");
  require(Number.isSafeInteger(tx.nonce) && tx.nonce >= 0, "Invalid transaction nonce");
  require(isHexString(tx.data) && tx.data.length <= 2 + 49152 * 2, "Invalid or oversized transaction data");
  return {
    type: tx.type, chainId: tx.chainId.toString(), nonce: tx.nonce, to: tx.to, value: "0", data: tx.data,
    gasLimit: tx.gasLimit.toString(),
    ...(tx.type === 0 ? { gasPrice: tx.gasPrice.toString() } : {
      maxFeePerGas: tx.maxFeePerGas.toString(), maxPriorityFeePerGas: tx.maxPriorityFeePerGas.toString(), accessList: tx.accessList,
    }),
  };
}

function reserved(stage) {
  return BigInt(stage.request.gasLimit) * BigInt(stage.request.gasPrice ?? stage.request.maxFeePerGas);
}

function validateStage(stage, owner) {
  fields(stage, ["name", "kind", "limits", "expectedRuntimeHash", "request", "rawTransaction", "transactionHash", "address", "state"], ["receipt", "runtimeCodeHash"]);
  require(typeof stage.name === "string" && /^[A-Za-z][A-Za-z0-9_-]{0,95}$/.test(stage.name), "Invalid deployment stage name");
  require(["deploy", "call"].includes(stage.kind), "Invalid deployment stage kind");
  require(["prepared", "submitted", "mined", "verified", "failed"].includes(stage.state), "Invalid deployment stage state");
  require(isHexString(stage.rawTransaction) && stage.rawTransaction.length <= 2 + 51200 * 2, "Invalid raw transaction");
  const tx = Transaction.from(stage.rawTransaction);
  const signedRequest = request(tx);
  require(same(stage.request, signedRequest), "Journal request differs from signed transaction");
  require(tx.from === owner.relayer, "Journal transaction has a different relayer");
  require(stage.transactionHash === tx.hash && stage.transactionHash === keccak256(stage.rawTransaction), "Journal transaction hash mismatch");
  require((stage.kind === "deploy") === (tx.to === null), "Journal transaction target mismatch");
  require(stage.address === (tx.to ?? getCreateAddress({ from: tx.from, nonce: tx.nonce })), "Journal deployment address mismatch");
  require(stage.expectedRuntimeHash === hash(stage.expectedRuntimeHash), "Invalid expected runtime hash");
  const caps = limits(stage.limits);
  require(same(caps, stage.limits), "Noncanonical journal limits");
  require(tx.gasLimit <= BigInt(caps.maxGasLimit), "Transaction exceeds its gas cap");
  const fee = tx.gasPrice ?? tx.maxFeePerGas;
  require(fee !== null && fee > 0n && fee <= BigInt(caps.maxFeePerGas), "Transaction exceeds its fee cap");
  if (tx.type === 2) require(tx.maxPriorityFeePerGas <= tx.maxFeePerGas, "Priority fee exceeds total fee cap");
  if (stage.receipt !== undefined) validateReceipt(stage.receipt, stage, owner);
  require(["mined", "verified", "failed"].includes(stage.state) === (stage.receipt !== undefined), "Journal receipt/state mismatch");
  if (stage.state === "failed") require(stage.receipt.status === 0, "Failed stage has a successful receipt");
  if (stage.state === "mined" || stage.state === "verified") require(stage.receipt.status === 1, "Mined stage has a failed receipt");
  if (stage.runtimeCodeHash !== undefined) hash(stage.runtimeCodeHash);
  if (stage.state === "verified") require(stage.runtimeCodeHash === stage.expectedRuntimeHash, "Verified runtime hash mismatch");
  return stage;
}

function receiptRecord(receipt) {
  const quantity = (value) => {
    require(typeof value === "string" && /^0x(?:0|[1-9a-f][0-9a-f]*)$/i.test(value) && value.length <= 66, "Invalid receipt RPC quantity");
    return BigInt(value);
  };
  const from = typeof receipt.from === "string" && isHexString(receipt.from, 20) ? getAddress(receipt.from) : null;
  const to = receipt.to === null ? null : typeof receipt.to === "string" && isHexString(receipt.to, 20) ? getAddress(receipt.to) : undefined;
  const contractAddress = receipt.contractAddress === null ? null
    : typeof receipt.contractAddress === "string" && isHexString(receipt.contractAddress, 20) ? getAddress(receipt.contractAddress) : undefined;
  return {
    transactionHash: receipt.transactionHash, blockHash: receipt.blockHash, blockNumber: Number(quantity(receipt.blockNumber)),
    from, to, contractAddress, status: Number(quantity(receipt.status)), gasUsed: quantity(receipt.gasUsed).toString(),
  };
}

function validateReceipt(receipt, stage, owner) {
  fields(receipt, ["transactionHash", "blockHash", "blockNumber", "from", "to", "contractAddress", "status", "gasUsed"]);
  require(receipt.transactionHash === stage.transactionHash && hash(receipt.blockHash) === receipt.blockHash, "Journal receipt hash mismatch");
  require(Number.isSafeInteger(receipt.blockNumber) && receipt.blockNumber >= 0, "Invalid receipt block number");
  require(receipt.from === owner.relayer && receipt.to === stage.request.to, "Journal receipt sender or target mismatch");
  require(receipt.status === 0 || receipt.status === 1, "Invalid receipt status");
  require(typeof receipt.gasUsed === "string" && /^[0-9]+$/.test(receipt.gasUsed)
    && BigInt(receipt.gasUsed) <= BigInt(stage.request.gasLimit), "Invalid receipt gas usage");
  if (receipt.status === 1) require(receipt.contractAddress === (stage.kind === "deploy" ? stage.address : null), "Receipt contract address mismatch");
}

function validateJournal(value, expected) {
  fields(value, ["version", "identity", "stages"]);
  require(value.version === VERSION && same(identity(value.identity), expected), "Deployment journal identity/source/profile mismatch");
  require(Array.isArray(value.stages) && value.stages.length <= 64, "Invalid deployment stages");
  const names = new Set();
  let total = 0n;
  for (const [index, stage] of value.stages.entries()) {
    validateStage(stage, expected);
    require(!names.has(stage.name), "Duplicate deployment stage");
    names.add(stage.name);
    if (index) {
      const previous = value.stages[index - 1];
      require(previous.state === "verified", "Unfinished stage precedes a later transaction");
      require(stage.request.nonce === previous.request.nonce + 1, "Journal nonce sequence mismatch");
      require(stage.limits.maxTotalCost === previous.limits.maxTotalCost, "Journal budget changed between stages");
    }
    total += reserved(stage);
    require(total <= BigInt(stage.limits.maxTotalCost), "Journal exceeds its total testnet budget");
  }
  return value;
}

async function readJson(path, maxBytes) {
  const file = await open(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const stat = await file.stat();
    require(stat.isFile() && stat.uid === process.getuid() && (stat.mode & 0o777) === 0o600, "Journal and lock files must be owned regular files with mode 0600");
    require(stat.size > 0 && stat.size <= maxBytes, "Journal file size exceeds its limit");
    const buffer = Buffer.alloc(maxBytes + 1);
    let length = 0;
    while (length < buffer.length) {
      const { bytesRead } = await file.read(buffer, length, buffer.length - length, length);
      if (!bytesRead) break;
      length += bytesRead;
    }
    require(length <= maxBytes, "Journal file size exceeds its limit");
    try { return { value: JSON.parse(buffer.subarray(0, length).toString("utf8")), stat }; }
    catch { throw new Error("Invalid journal JSON; preserve the file for inspection"); }
  } finally {
    await file.close();
  }
}

async function directory(path) {
  const file = await open(dirname(path), constants.O_RDONLY | constants.O_DIRECTORY | constants.O_NOFOLLOW);
  const stat = await file.stat();
  if (!stat.isDirectory() || stat.uid !== process.getuid() || (stat.mode & 0o022) !== 0) {
    await file.close();
    throw new Error("Journal directory must be owned and not writable by other users");
  }
  return file;
}

async function writeAtomic(path, value, dir) {
  const data = JSON.stringify(value, null, 2) + "\n";
  require(Buffer.byteLength(data) <= MAX_BYTES, "Deployment journal exceeds its size limit");
  const temporary = join(dirname(path), `.${basename(path)}.${randomBytes(12).toString("hex")}.tmp`);
  const file = await open(temporary, constants.O_WRONLY | constants.O_CREAT | constants.O_EXCL | constants.O_NOFOLLOW, 0o600);
  let closed = false;
  try {
    await file.chmod(0o600);
    await file.writeFile(data);
    await file.sync();
    await file.close();
    closed = true;
    await rename(temporary, path);
    await dir.sync();
  } catch (error) {
    if (!closed) await file.close();
    await unlink(temporary).catch((failure) => { if (failure.code !== "ENOENT") throw failure; });
    throw error;
  }
}

function lockRecord(value) {
  fields(value, ["version", "id", "pid"]);
  require(value.version === LOCK_VERSION && /^[0-9a-f]{32}$/.test(value.id)
    && Number.isSafeInteger(value.pid) && value.pid > 0, "Invalid deployment lock; inspect it manually");
  return value;
}

async function removeLock(path, expected, stat, dir) {
  const current = await readJson(path, 4096);
  require(same(lockRecord(current.value), expected) && current.stat.ino === stat.ino && current.stat.dev === stat.dev, "Deployment lock changed; refusing to remove it");
  await unlink(path);
  await dir.sync();
}

export async function clearDeploymentLock(path, expectedLockId) {
  const lockPath = `${path}.lock`;
  const dir = await directory(path);
  try {
    const { value, stat } = await readJson(lockPath, 4096);
    const record = lockRecord(value);
    require(record.id === expectedLockId, "Lock ID differs; inspect the lock before explicitly clearing it");
    try {
      process.kill(record.pid, 0);
      throw new Error("Lock owner process is still running; stop it before clearing the lock");
    } catch (error) {
      if (error.code !== "ESRCH") throw error;
    }
    await removeLock(lockPath, record, stat, dir);
  } finally {
    await dir.close();
  }
}

export async function withDeploymentJournal(path, deploymentIdentity, action) {
  const expected = identity(deploymentIdentity);
  const dir = await directory(path);
  const lockPath = `${path}.lock`;
  const lock = { version: LOCK_VERSION, id: randomBytes(16).toString("hex"), pid: process.pid };
  let lockFile, lockStat;
  try {
    try { lockFile = await open(lockPath, constants.O_WRONLY | constants.O_CREAT | constants.O_EXCL | constants.O_NOFOLLOW, 0o600); }
    catch (error) {
      if (error.code !== "EEXIST") throw error;
      const existing = lockRecord((await readJson(lockPath, 4096)).value);
      throw new Error(`Deployment journal is locked by pid ${existing.pid}, lock ID ${existing.id}; stale locks require explicit clearDeploymentLock`);
    }
    await lockFile.chmod(0o600);
    await lockFile.writeFile(JSON.stringify(lock) + "\n");
    await lockFile.sync();
    lockStat = await lockFile.stat();
    await dir.sync();
    let state;
    try { state = validateJournal((await readJson(path, MAX_BYTES)).value, expected); }
    catch (error) {
      if (error.code !== "ENOENT") throw error;
      state = { version: VERSION, identity: expected, stages: [] };
      await writeAtomic(path, state, dir);
    }
    let unusable = false;
    const checkLock = async () => {
      const current = await readJson(lockPath, 4096);
      require(same(lockRecord(current.value), lock) && current.stat.ino === lockStat.ino && current.stat.dev === lockStat.dev, "Deployment journal lock changed");
    };
    const save = async () => {
      try {
        await checkLock();
        validateJournal(state, expected);
        await writeAtomic(path, state, dir);
      } catch (error) {
        unusable = true;
        throw error;
      }
    };
    let busy = false;
    async function execute(kind, options) {
      require(!busy, "Deployment stages must execute sequentially");
      require(!unusable, "Journal operation failed; close and inspect the journal before resuming");
      busy = true;
      try {
        const { name, signer, data, expectedRuntimeHash, timeoutMs = 120000 } = options;
        require(typeof name === "string" && /^[A-Za-z][A-Za-z0-9_-]{0,95}$/.test(name), "Invalid deployment stage name");
        require(Number.isSafeInteger(timeoutMs) && timeoutMs > 0 && timeoutMs <= 600000, "Invalid transaction wait timeout");
        require(isHexString(data) && data.length > 2 && data.length <= 2 + 49152 * 2, "Invalid transaction data");
        const target = kind === "call" ? address(options.to) : null;
        require(kind !== "deploy" || options.to === undefined, "Deployments cannot specify a target address");
        const caps = limits(options.limits);
        const runtimeHash = hash(expectedRuntimeHash);
        require(runtimeHash !== keccak256("0x"), "Runtime hash must identify a deployed contract");
        const provider = signer.provider;
        require(provider && address(await signer.getAddress()) === expected.relayer, "Signer differs from journal relayer");
        const rpc = async (method, params) => {
          try { return await provider.send(method, params); }
          catch { throw new Error(`RPC ${method} failed; preserve the journal and retry after checking the endpoint`); }
        };
        const quantity = (value) => {
          require(typeof value === "string" && /^0x(?:0|[1-9a-f][0-9a-f]*)$/i.test(value) && value.length <= 66, "Invalid RPC quantity");
          return BigInt(value);
        };
        const checkChain = async () => require(quantity(await rpc("eth_chainId", [])) === CHAIN_ID, "Refusing to send outside BrainChain testnet");
        const pendingNonce = async () => {
          const nonce = Number(quantity(await rpc("eth_getTransactionCount", [expected.relayer, "pending"])));
          require(Number.isSafeInteger(nonce) && nonce >= 0, "Invalid relayer nonce");
          return nonce;
        };
        const checkTarget = async () => {
          if (target) require(keccak256(await rpc("eth_getCode", [target, "latest"])) === runtimeHash, "Target runtime code differs from the planned hash");
        };
        const readReceipt = async (txHash) => {
          const raw = await rpc("eth_getTransactionReceipt", [txHash]);
          return raw === null ? null : receiptRecord(raw);
        };
        const checkCanonical = async (record, txHash) => {
          const fresh = await readReceipt(txHash);
          require(fresh && same(fresh, record), "Mined receipt changed; inspect for a reorganization before continuing");
          const block = await rpc("eth_getBlockByNumber", [toQuantity(record.blockNumber), false]);
          require(block && block.hash === record.blockHash && quantity(block.number) === BigInt(record.blockNumber), "Receipt block is no longer canonical; inspect for a reorganization before continuing");
          await checkChain();
        };
        await checkChain();
        await checkTarget();
        let stage = state.stages.find((entry) => entry.name === name);
        if (stage) {
          require(stage.kind === kind && stage.request.to === target && stage.request.data === data.toLowerCase()
            && stage.expectedRuntimeHash === runtimeHash && same(stage.limits, caps), "Resumed stage parameters differ from its signed transaction");
        } else {
          require(state.stages.every((entry) => entry.state === "verified"), "Resolve the existing unfinished stage before preparing another transaction");
          for (const previousStage of state.stages) await checkCanonical(previousStage.receipt, previousStage.transactionHash);
          const previous = state.stages.at(-1);
          if (previous) require(previous.limits.maxTotalCost === caps.maxTotalCost, "Total budget cannot change between stages");
          const nonce = await pendingNonce();
          if (previous) require(nonce === previous.request.nonce + 1, "Relayer nonce changed outside this journal");
          const quotedFee = quantity(await rpc("eth_gasPrice", []));
          require(quotedFee > 0n && quotedFee <= BigInt(caps.maxFeePerGas), "Quoted transaction fee exceeds the fee cap");
          let populated;
          try { populated = await signer.populateTransaction({ type: 0, gasPrice: quotedFee, chainId: CHAIN_ID, nonce, to: target, data, value: 0n }); }
          catch { throw new Error("Unable to populate the transaction; preserve the journal and inspect RPC availability and simulation results"); }
          require(BigInt(populated.chainId) === CHAIN_ID && populated.nonce === nonce && (populated.to ?? null) === target
            && populated.data.toLowerCase() === data.toLowerCase() && BigInt(populated.value ?? 0) === 0n
            && populated.type === 0 && BigInt(populated.gasPrice) === quotedFee, "Populated transaction changed the requested deployment or quoted fee");
          const gas = BigInt(populated.gasLimit);
          const fee = BigInt(populated.gasPrice ?? populated.maxFeePerGas);
          require(gas > 0n && gas <= BigInt(caps.maxGasLimit), "Estimated transaction exceeds the gas cap");
          require(fee > 0n && fee <= BigInt(caps.maxFeePerGas), "Estimated transaction exceeds the fee cap");
          require(state.stages.reduce((sum, entry) => sum + reserved(entry), 0n) + gas * fee <= BigInt(caps.maxTotalCost), "Transaction exceeds the cumulative testnet budget");
          let raw;
          try { raw = await signer.signTransaction(populated); }
          catch { throw new Error("Unable to sign the transaction; no transaction was broadcast"); }
          const tx = Transaction.from(raw);
          stage = {
            name, kind, limits: caps, expectedRuntimeHash: runtimeHash, request: request(tx), rawTransaction: raw,
            transactionHash: tx.hash, address: target ?? getCreateAddress({ from: tx.from, nonce: tx.nonce }), state: "prepared",
          };
          require(stage.request.nonce === nonce && stage.request.to === target && stage.request.data === data.toLowerCase(), "Signer changed the requested transaction");
          state.stages.push(stage);
          await save();
        }
        require(stage.state !== "failed", "Transaction mined with a revert; preserve this journal and investigate before a new deployment");
        let receipt = await readReceipt(stage.transactionHash);
        if (!receipt) {
          require(stage.receipt === undefined, "Previously mined transaction is no longer confirmed; inspect the chain before continuing");
          let known = await rpc("eth_getTransactionByHash", [stage.transactionHash]);
          if (!known) {
            const nonce = await pendingNonce();
            require(nonce === stage.request.nonce, "Signed transaction is unknown but its nonce is no longer available; inspect before resuming");
            await checkChain();
            await checkTarget();
            await checkLock();
            if (options.beforeBroadcast) await options.beforeBroadcast({ request: structuredClone(stage.request), transactionHash: stage.transactionHash, address: stage.address });
            await checkChain();
            await checkTarget();
            await checkLock();
            try {
              const submitted = await provider.broadcastTransaction(stage.rawTransaction);
              require(submitted.hash === stage.transactionHash, "Broadcast returned a different transaction hash");
            } catch {
              receipt = await readReceipt(stage.transactionHash);
              known = await rpc("eth_getTransactionByHash", [stage.transactionHash]);
              if (!receipt && !known) throw new Error(`Broadcast outcome is unknown for ${stage.transactionHash}; resume with this journal`);
            }
          }
          stage.state = "submitted";
          await save();
          if (!receipt) {
            try { await provider.waitForTransaction(stage.transactionHash, 1, timeoutMs); }
            catch {
              receipt = await readReceipt(stage.transactionHash);
              if (!receipt) throw new Error(`Transaction ${stage.transactionHash} could not be confirmed; resume with the same journal`);
            }
            if (!receipt) receipt = await readReceipt(stage.transactionHash);
          }
          require(receipt, `Transaction ${stage.transactionHash} is still pending; resume with the same journal`);
        }
        const observed = receipt;
        validateReceipt(observed, stage, expected);
        if (stage.receipt) require(same(stage.receipt, observed), "Mined receipt changed; inspect for a reorganization before continuing");
        stage.receipt = observed;
        stage.state = observed.status === 1 ? (stage.state === "verified" ? "verified" : "mined") : "failed";
        await save();
        require(observed.status === 1, "Transaction mined with a revert; no replacement was attempted");
        const code = await rpc("eth_getCode", [stage.address, { blockHash: observed.blockHash, requireCanonical: true }]);
        if (stage.state === "verified") require(keccak256(code) === runtimeHash, "Previously verified runtime code changed");
        stage.runtimeCodeHash = keccak256(code);
        await save();
        require(code !== "0x" && stage.runtimeCodeHash === runtimeHash, "Mined runtime code differs from the planned hash");
        await checkCanonical(observed, stage.transactionHash);
        stage.state = "verified";
        await save();
        await checkCanonical(observed, stage.transactionHash);
        return {
          name, address: stage.address, transactionHash: stage.transactionHash, gasUsed: observed.gasUsed,
          runtimeCodeHash: stage.runtimeCodeHash, creationCodeHash: kind === "deploy" ? keccak256(data) : undefined,
          blockNumber: observed.blockNumber,
        };
      } catch (error) {
        unusable = true;
        throw error;
      } finally {
        busy = false;
      }
    }
    return await action({
      hasStage: (name) => state.stages.some((stage) => stage.name === name),
      deploy: (options) => execute("deploy", options),
      submit: (options) => execute("call", options),
    });
  } finally {
    try {
      if (lockFile) {
        await lockFile.close();
        if (lockStat) await removeLock(lockPath, lock, lockStat, dir);
      }
    } finally {
      await dir.close();
    }
  }
}
