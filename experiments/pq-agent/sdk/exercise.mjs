import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { constants } from "node:fs";
import { link, mkdir, open, readFile, unlink } from "node:fs/promises";
import { basename, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { Interface, getAddress, id, isHexString, keccak256, toQuantity, toUtf8Bytes } from "ethers";
import { loadVerificationArtifacts, verifyAccount } from "./account-verification.mjs";
import { withDeploymentJournal } from "./deployment-journal.mjs";
import { prepareRelay, TESTNET_LIMITS } from "./relay.mjs";
import { CONTEXT_VERSION, REQUEST_VERSION, prepareIntent, signIntent, verifyIntent } from "./requests.mjs";
import { signReceipt, verifyReceipt } from "./receipts.mjs";
import { assertSourceUnchanged } from "./provenance.mjs";

const ROOT = new URL("../", import.meta.url);
const UNIT = 1_000_000n;
const VERSION = "brainchain.pq-testnet-exercise.v1";
const tokenABI = new Interface([
  "function decimals() view returns (uint8)", "function FAUCET_AMOUNT() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)", "function allowance(address,address) view returns (uint256)",
  "function faucet()", "function transfer(address,uint256) returns (bool)",
]);

const json = (value) => JSON.parse(JSON.stringify(value, (_, item) => typeof item === "bigint" ? item.toString() : item));
const digest = (value) => keccak256(toUtf8Bytes(JSON.stringify(value)));

export function exerciseTiming(now, config, wallTime = Math.floor(Date.now() / 1000)) {
  now = BigInt(now);
  const minDuration = BigInt(config.minDuration), maxDuration = BigInt(config.maxDuration);
  assert(BigInt(config.minBounty) <= 10n * UNIT, "TaskBoard minimum bounty exceeds the fixed exercise limit");
  assert(minDuration > 0n && minDuration + 120n <= maxDuration, "TaskBoard duration cannot support the fixed exercise");
  const desired = minDuration + 3600n > 7200n ? minDuration + 3600n : 7200n;
  const duration = desired < maxDuration ? desired : maxDuration;
  assert(duration < 86400n, "Exercise deadline must precede the fixed session expiry");
  const reference = now > BigInt(wallTime) ? now : BigInt(wallTime);
  return { startedAt: reference.toString(), validAfter: now.toString(), deadline: (reference + duration).toString(), expiry: (reference + 86400n).toString() };
}

export function exerciseRequests(run) {
  const request = (action, parameters) => json({ version: REQUEST_VERSION, suite: "ML-DSA-65", context: run.context, action, parameters });
  const grant = { keyHash: run.keys.session.keyHash, perPostCap: 10n * UNIT, totalCap: 25n * UNIT, validAfter: run.validAfter, validUntil: run.expiry };
  const authorization = request("authorize", { grant, nonce: "0", expiry: run.expiry });
  const delegationId = prepareIntent(authorization, run.trusted, 0).digest;
  const post = (bounty, nonce) => request("post", {
    id: delegationId, bounty, nonce, deadline: run.deadline, expiry: run.expiry,
    briefHash: id(`BrainChain PQ testnet authorization exercise ${run.id} request ${nonce}`),
    briefURI: `urn:brainchain:pq-testnet:${run.id.slice(2)}:request:${nonce}`,
  });
  return {
    delegationId, authorize: authorization,
    first: post(10n * UNIT, "0"), second: post(10n * UNIT, "1"),
    overPost: post(11n * UNIT, "0"), overTotal: post(6n * UNIT, "2"), afterRevocation: post(UNIT, "2"),
    revoke: request("revoke", { id: delegationId, nonce: "1", expiry: run.expiry }),
    withdraw: request("withdraw", { to: run.relayer, amount: 80n * UNIT, nonce: "2", expiry: run.expiry }),
  };
}

export function postedTask(receipt, accountABI, boardABI, context, envelope) {
  const parsed = (target, abi, event) => receipt.logs.filter((log) => getAddress(log.address) === target)
    .map((log) => { try { return abi.parseLog(log); } catch { return null; } }).filter((log) => log?.name === event);
  const accountEvents = parsed(context.account, accountABI, "Posted");
  const boardEvents = parsed(context.board, boardABI, "Posted");
  assert.equal(accountEvents.length, 1, "Expected one PQ account Posted event");
  assert.equal(boardEvents.length, 1, "Expected one TaskBoard Posted event");
  const a = accountEvents[0].args, b = boardEvents[0].args, p = envelope.request.parameters;
  assert.equal(a.id, p.id, "Posted delegation differs from the signed intent");
  assert.equal(a.digest, envelope.digest, "Posted digest differs from the signed intent");
  assert.equal(a.bounty.toString(), p.bounty);
  assert.equal(a.taskId, b.id);
  assert.equal(getAddress(b.poster), context.account);
  assert.equal(b.bounty.toString(), p.bounty);
  assert.equal(b.deadline.toString(), p.deadline);
  assert.equal(b.briefHash, p.briefHash);
  assert.equal(b.briefURI, p.briefURI);
  return { taskId: a.taskId.toString(), transactionHash: receipt.transactionHash, poster: context.account, bounty: p.bounty, briefHash: p.briefHash, deadline: p.deadline };
}

async function privateDirectory(path) {
  await mkdir(path, { recursive: true, mode: 0o700 });
  const file = await open(path, constants.O_RDONLY | constants.O_DIRECTORY | constants.O_NOFOLLOW);
  const info = await file.stat();
  if (info.uid !== process.getuid() || (info.mode & 0o777) !== 0o700) {
    await file.close();
    throw new Error("Exercise evidence directory must be owned and have mode 0700");
  }
  return file;
}

export async function readExerciseRecord(path) {
  const file = await open(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const info = await file.stat();
    assert(info.isFile() && info.uid === process.getuid() && (info.mode & 0o777) === 0o600, "Exercise records must be owned regular files with mode 0600");
    assert(info.size > 0 && info.size <= 1024 * 1024, "Invalid exercise record size");
    const buffer = Buffer.alloc(1024 * 1024 + 1);
    let length = 0;
    while (length < buffer.length) {
      const { bytesRead } = await file.read(buffer, length, buffer.length - length, length);
      if (!bytesRead) break;
      length += bytesRead;
    }
    assert(length <= 1024 * 1024, "Exercise record exceeds its size limit");
    return JSON.parse(buffer.subarray(0, length).toString("utf8"));
  } finally { await file.close(); }
}

export async function saveExerciseRecord(path, value) {
  const directory = await privateDirectory(dirname(path));
  const temporary = join(dirname(path), `.${basename(path)}.${randomBytes(12).toString("hex")}.tmp`);
  let file;
  try {
    const data = JSON.stringify(json(value), null, 2) + "\n";
    assert(Buffer.byteLength(data) <= 1024 * 1024, "Exercise record exceeds its size limit");
    file = await open(temporary, constants.O_WRONLY | constants.O_CREAT | constants.O_EXCL | constants.O_NOFOLLOW, 0o600);
    await file.chmod(0o600);
    await file.writeFile(data);
    await file.sync();
    await file.close();
    file = undefined;
    await link(temporary, path);
    await directory.sync();
  } finally {
    if (file) await file.close();
    await unlink(temporary).catch((error) => { if (error.code !== "ENOENT") throw error; });
    await directory.close();
  }
}

async function retained(path, make, validate) {
  let value;
  try { value = await readExerciseRecord(path); }
  catch (error) { if (error.code !== "ENOENT") throw error; }
  if (value !== undefined) { await validate(value); return value; }
  value = json(await make());
  await validate(value);
  await saveExerciseRecord(path, value);
  return value;
}

export async function runExercise({ provider, manifest, owner, session, worker, relayer, outputDir, journalPath, prototypeSource, environment = "isolated local Anvil; no public-chain broadcast" }) {
  assert(["isolated local Anvil; no public-chain broadcast", "public BrainChain testnet"].includes(environment), "Unsupported exercise environment label");
  const artifacts = await loadVerificationArtifacts();
  const accountABI = new Interface(artifacts.account.abi);
  const boardABI = new Interface(JSON.parse(await readFile(new URL("out/TaskBoard.sol/TaskBoard.json", ROOT), "utf8")).abi);
  const initial = await verifyAccount(provider, manifest, artifacts);
  assert.equal(owner.keyHash, initial.ownerKeyHash, "Root key differs from the deployed PQ account");
  assert.equal(new Set([owner.keyHash, session.keyHash, worker.keyHash]).size, 3, "Root, session and worker keys must be distinct");
  const wallet = getAddress(await relayer.getAddress());
  const context = initial.context;
  const publicKey = (signer) => ({ publicKeyHash: signer.publicKeyHash, keyHash: signer.keyHash });
  const keys = { owner: publicKey(owner), session: publicKey(session), worker: publicKey(worker) };
  const call = async (abi, target, method, args = [], blockTag = "latest") => {
    const bytes = await provider.send("eth_call", [{ to: target, data: abi.encodeFunctionData(method, args) }, blockTag]);
    return abi.decodeFunctionResult(method, bytes);
  };
  const pin = async () => {
    assert.equal(BigInt(await provider.send("eth_chainId", [])), 274630n, "Exercise RPC left BrainChain testnet");
    const block = await provider.send("eth_getBlockByNumber", ["latest", false]);
    assert(block && isHexString(block.hash, 32), "Missing exercise block");
    return { number: BigInt(block.number).toString(), hash: block.hash, timestamp: BigInt(block.timestamp).toString() };
  };
  const canonical = async (block) => {
    const current = await provider.send("eth_getBlockByNumber", [toQuantity(BigInt(block.number)), false]);
    assert(current?.hash?.toLowerCase() === block.hash.toLowerCase(), "Exercise evidence block was reorganized; inspect before continuing");
  };
  const tag = (block) => ({ blockHash: block.hash, requireCanonical: true });
  const output = await privateDirectory(outputDir);
  await output.close();
  const run = await retained(join(outputDir, "run.json"), async () => {
    const block = await pin();
    const blockTag = tag(block);
    const [accountBalance] = await call(tokenABI, context.token, "balanceOf", [context.account], blockTag);
    const [ownerNonce] = await call(accountABI, context.account, "ownerNonce", [], blockTag);
    assert.equal(accountBalance, 0n, "Start this exercise only with an unfunded PQ account");
    assert.equal(ownerNonce, 0n, "Start this exercise only with an unused PQ root nonce");
    assert.equal((await call(tokenABI, context.token, "decimals", [], blockTag))[0], 6n, "Exercise requires six-decimal tUSDG");
    const config = await call(boardABI, context.board, "config", [], blockTag);
    const [relayerBalance] = await call(tokenABI, context.token, "balanceOf", [wallet], blockTag);
    const timing = exerciseTiming(block.timestamp, config);
    const needsFaucet = relayerBalance < 100n * UNIT;
    if (needsFaucet) assert.equal((await call(tokenABI, context.token, "FAUCET_AMOUNT", [], blockTag))[0], 100n * UNIT, "Unexpected testnet faucet amount");
    await canonical(block);
    return {
      version: VERSION, environment, id: digest({ context, block: block.hash, keys }), ...timing, context, keys, relayer: wallet,
      trusted: { version: CONTEXT_VERSION, suite: "ML-DSA-65", ...context, ownerKeyHash: owner.keyHash },
      funding: (100n * UNIT).toString(), perPostCap: (10n * UNIT).toString(), totalCap: (25n * UNIT).toString(),
      needsFaucet, initialRelayerBalance: relayerBalance.toString(), codeHashes: initial.codeHashes,
      prototypeSource, initialBlock: block,
    };
  }, async (value) => {
    assert.equal(value.version, VERSION);
    assert.equal(value.environment, environment);
    assert.deepEqual(value.context, context, "Retained exercise domain differs");
    assert.deepEqual(value.keys, keys, "Retained exercise signer identities differ");
    assert.equal(value.relayer, wallet, "Retained exercise relayer differs");
    assert.deepEqual(value.codeHashes, initial.codeHashes, "Retained exercise runtime pins differ");
    assert.deepEqual(value.prototypeSource, prototypeSource, "Retained exercise source differs; use the original source revision");
    assert.equal(value.funding, (100n * UNIT).toString());
    assert.equal(value.perPostCap, (10n * UNIT).toString());
    assert.equal(value.totalCap, (25n * UNIT).toString());
    assert.equal(typeof value.needsFaucet, "boolean");
    assert(isHexString(value.id, 32));
    assert(BigInt(value.validAfter) <= BigInt(value.startedAt));
    assert(BigInt(value.expiry) === BigInt(value.startedAt) + 86400n);
    assert(BigInt(value.deadline) > BigInt(value.startedAt) && BigInt(value.deadline) < BigInt(value.expiry));
    await canonical(value.initialBlock);
  });
  const runHash = digest(run);
  const requests = exerciseRequests(run);
  const trusted = { ...run.trusted, delegation: { id: requests.delegationId, keyHash: session.keyHash } };
  const envelopes = {};
  for (const [name, request] of Object.entries(requests)) {
    if (name === "delegationId") continue;
    const signer = request.action === "post" ? session : owner;
    envelopes[name] = await retained(join(outputDir, "envelopes", `${name}.json`), () => signIntent(signer, request, trusted), (value) => {
      verifyIntent(value, trusted, 0);
      assert.equal(value.digest, prepareIntent(request, trusted, 0).digest, "Retained signed intent differs from the exercise");
    });
  }
  const evidence = async (name, make) => retained(join(outputDir, "checks", `${name}.json`), async () => {
    const block = await pin();
    const result = await make(block, tag(block));
    await canonical(block);
    return { version: "brainchain.pq-exercise-evidence.v1", runHash, name, block, ...result };
  }, async (value) => {
    assert.equal(value.runHash, runHash, "Retained evidence belongs to a different exercise");
    assert.equal(value.name, name);
    await canonical(value.block);
  });
  const checks = [];
  const reject = async (name, expectedError, data) => {
    const result = await evidence(name, async (_, blockTag) => {
      let observedError, errorData;
      try { await provider.send("eth_call", [{ from: wallet, to: context.account, data }, blockTag]); }
      catch (error) {
        const candidate = error.data ?? error.info?.error?.data;
        errorData = typeof candidate === "string" ? candidate : candidate?.data;
        if (isHexString(errorData)) {
          try { observedError = accountABI.parseError(errorData)?.name; } catch { /* Unknown errors are rejected below. */ }
        }
      }
      assert.equal(observedError, expectedError, `Unexpected result for ${name}`);
      return { result: "rejected", expectedError, observedError, callDataHash: keccak256(data), transaction: { from: wallet, to: context.account, data }, errorData };
    });
    assert.equal(result.expectedError, expectedError);
    assert.equal(result.observedError, expectedError);
    assert.equal(result.callDataHash, keccak256(data));
    checks.push({ name, result: result.result, expectedError, observedError: result.observedError, block: result.block, callDataHash: result.callDataHash, evidenceFile: `checks/${name}.json` });
  };
  const receiptFor = async (result) => {
    const receipt = await provider.send("eth_getTransactionReceipt", [result.transactionHash]);
    assert(receipt?.status === "0x1" && BigInt(receipt.blockNumber) === BigInt(result.blockNumber), "Missing successful exercise receipt");
    await canonical({ number: result.blockNumber.toString(), hash: receipt.blockHash });
    return receipt;
  };
  const identity = {
    chainId: "274630", relayer: wallet, ownerKeyHash: owner.keyHash, board: context.board, token: context.token,
    sourceHash: prototypeSource.sha256, sourceRevision: prototypeSource.revision,
    profileHash: digest({ runHash, limits: TESTNET_LIMITS }),
  };
  const transactions = [], tasks = [];
  return withDeploymentJournal(journalPath, identity, async (journal) => {
    const send = async (name, to, data, runtimeHash, beforeBroadcast) => {
      const result = await journal.submit({
        name, signer: relayer, to, data, expectedRuntimeHash: runtimeHash, limits: TESTNET_LIMITS,
        beforeBroadcast: async () => {
          await assertSourceUnchanged(prototypeSource);
          const current = await verifyAccount(provider, manifest, artifacts);
          assert.deepEqual(current.codeHashes, run.codeHashes, "Exercise runtime pins changed before broadcast");
          await beforeBroadcast();
        },
      });
      transactions.push(json(result));
      return result;
    };
    const tokenSend = (name, method, args, before) => send(name, context.token, tokenABI.encodeFunctionData(method, args), run.codeHashes.token, async () => {
      if (before) await before();
      const result = await provider.send("eth_call", [{ from: wallet, to: context.token, data: tokenABI.encodeFunctionData(method, args) }, "latest"]);
      if (method === "transfer") assert.equal(tokenABI.decodeFunctionResult(method, result)[0], true, "Test token refused the funding transfer");
    });
    const intent = (name, envelope) => send(name, envelope.transaction.to, envelope.transaction.data, run.codeHashes.account,
      () => prepareRelay(provider, envelope, trusted, manifest, wallet));
    if (run.needsFaucet) await tokenSend("faucet", "faucet", []);
    await tokenSend("fund-account", "transfer", [context.account, 100n * UNIT], async () => {
      assert.equal((await call(tokenABI, context.token, "balanceOf", [context.account]))[0], 0n, "Refusing to fund an already funded account");
      assert.equal((await call(accountABI, context.account, "ownerNonce"))[0], 0n, "Refusing to fund an already used account");
    });
    await evidence("funded", async (_, blockTag) => {
      const [balance] = await call(tokenABI, context.token, "balanceOf", [context.account], blockTag);
      assert.equal(balance, 100n * UNIT);
      return { balance: balance.toString() };
    });
    const rootArgs = [requests.authorize.parameters.grant, "0", run.expiry, owner.expandedKey, envelopes.authorize.signature];
    await reject("altered-root-grant", "BadSignature", accountABI.encodeFunctionData("authorize", [{ ...rootArgs[0], totalCap: 26n * UNIT }, ...rootArgs.slice(1)]));
    await reject("classical-root-signature", "BadSignature", accountABI.encodeFunctionData("authorize", [...rootArgs.slice(0, -1), relayer.signingKey.sign(envelopes.authorize.digest).serialized]));
    await intent("authorize", envelopes.authorize);
    await reject("per-post-cap", "CapExceeded", envelopes.overPost.transaction.data);
    const firstArgs = Array.from(accountABI.decodeFunctionData("postTask", envelopes.first.transaction.data));
    const alteredHash = [...firstArgs]; alteredHash[3] = id("unauthorized altered public exercise brief");
    await reject("altered-brief-hash", "BadSignature", accountABI.encodeFunctionData("postTask", alteredHash));
    const alteredURI = [...firstArgs]; alteredURI[4] = "urn:brainchain:pq-testnet:unauthorized-brief";
    await reject("altered-brief-uri", "BadSignature", accountABI.encodeFunctionData("postTask", alteredURI));
    const classical = [...firstArgs]; classical[8] = relayer.signingKey.sign(envelopes.first.digest).serialized;
    await reject("classical-session-signature", "BadSignature", accountABI.encodeFunctionData("postTask", classical));
    const first = await intent("post-first", envelopes.first);
    tasks.push(postedTask(await receiptFor(first), accountABI, boardABI, context, envelopes.first));
    await reject("post-replay", "BadNonce", envelopes.first.transaction.data);
    const second = await intent("post-second", envelopes.second);
    tasks.push(postedTask(await receiptFor(second), accountABI, boardABI, context, envelopes.second));
    await reject("cumulative-cap", "CapExceeded", envelopes.overTotal.transaction.data);
    const expectedReceipt = {
      chainId: context.chainId, account: context.account, board: context.board, taskId: tasks[0].taskId,
      delegationId: requests.delegationId, requestHash: requests.first.parameters.briefHash,
      resultHash: id(`BrainChain PQ public-testnet receipt statement ${run.id}`), signerKeyHash: worker.publicKeyHash,
    };
    const receiptInput = { ...expectedReceipt, resultURI: `urn:brainchain:pq-testnet:${run.id.slice(2)}:result:0`, issuedAt: run.startedAt };
    await retained(join(outputDir, "receipt-context.json"), () => expectedReceipt, (value) => assert.deepEqual(value, expectedReceipt));
    const workReceipt = await retained(join(outputDir, "work-receipt.json"), () => signReceipt(worker, receiptInput), (value) => {
      assert(verifyReceipt(value, { ...expectedReceipt, resultURI: receiptInput.resultURI, issuedAt: receiptInput.issuedAt }), "Worker receipt differs from expected context");
    });
    assert(!verifyReceipt(workReceipt, { ...expectedReceipt, taskId: tasks[1].taskId }));
    assert(!verifyReceipt(workReceipt, { ...expectedReceipt, signerKeyHash: owner.publicKeyHash }));
    execFileSync(process.execPath, [fileURLToPath(new URL("scripts/verify-receipt.mjs", ROOT)), join(outputDir, "work-receipt.json"), join(outputDir, "receipt-context.json")], { stdio: "pipe" });
    const allowed = await evidence("valid-before-revocation", async (_, blockTag) => {
      const result = await provider.send("eth_call", [{ from: wallet, to: context.account, data: envelopes.afterRevocation.transaction.data }, blockTag]);
      return { result: "accepted", expectedError: null, observedError: null, callDataHash: keccak256(envelopes.afterRevocation.transaction.data), simulatedTaskId: accountABI.decodeFunctionResult("postTask", result)[0].toString() };
    });
    assert.equal(allowed.result, "accepted");
    assert.equal(allowed.callDataHash, keccak256(envelopes.afterRevocation.transaction.data));
    checks.push({ name: allowed.name, result: "accepted", expectedError: null, observedError: null, block: allowed.block, callDataHash: allowed.callDataHash, evidenceFile: "checks/valid-before-revocation.json" });
    await intent("revoke", envelopes.revoke);
    await reject("revoked-session", "GrantRevoked", envelopes.afterRevocation.transaction.data);
    await intent("withdraw", envelopes.withdraw);
    const final = await evidence("final", async (_, blockTag) => {
      const delegation = await call(accountABI, context.account, "delegations", [requests.delegationId], blockTag);
      const [ownerNonce] = await call(accountABI, context.account, "ownerNonce", [], blockTag);
      const [balance] = await call(tokenABI, context.token, "balanceOf", [context.account], blockTag);
      const [allowance] = await call(tokenABI, context.token, "allowance", [context.account, context.board], blockTag);
      assert.equal(ownerNonce, 3n); assert.equal(delegation.spent, 20n * UNIT); assert.equal(delegation.nonce, 2n);
      assert.equal(delegation.revoked, true); assert.equal(balance, 0n); assert.equal(allowance, 0n);
      const taskStatuses = [];
      for (const task of tasks) {
        const [current] = await call(boardABI, context.board, "get", [task.taskId], blockTag);
        assert.equal(getAddress(current.poster), context.account);
        assert.equal(current.bounty, 10n * UNIT);
        assert.equal(current.briefHash, task.briefHash);
        taskStatuses.push({ taskId: task.taskId, status: current.status.toString() });
      }
      return { ownerNonce, spent: delegation.spent, sessionNonce: delegation.nonce, revoked: true, accountBalance: balance, withdrawn: 80n * UNIT, postedBounties: 20n * UNIT, taskStatuses };
    });
    await assertSourceUnchanged(prototypeSource);
    const report = {
      version: VERSION, result: "passed", environment, chainId: "274630", recordedAt: new Date().toISOString(), prototypeSource,
      context, codeHashes: run.codeHashes,
      run: { id: run.id, startedAt: run.startedAt, deadline: run.deadline, expiry: run.expiry, funding: run.funding, perPostCap: run.perPostCap, totalCap: run.totalCap,
        delegationId: requests.delegationId, recipient: wallet, ownerPublicKeyHash: owner.publicKeyHash, sessionPublicKeyHash: session.publicKeyHash, workerPublicKeyHash: worker.publicKeyHash },
      transactions, tasks, checks,
      receipt: { envelopeFile: "work-receipt.json", contextFile: "receipt-context.json", verifiedInFreshProcess: true, differentTaskRejected: true, wrongWorkerRejected: true },
      final: { ownerNonce: final.ownerNonce, spent: final.spent, sessionNonce: final.sessionNonce, revoked: final.revoked, accountBalance: final.accountBalance,
        withdrawn: final.withdrawn, postedBounties: final.postedBounties, taskStatuses: final.taskStatuses },
      limitations: [
        "Unaudited ML-DSA-65 account experiment; no production or chain-wide quantum-resistance claim.",
        "Negative checks use eth_call; failed transactions were not mined. Existing TaskBoard escrow remains governed by its original rules.",
        "Worker receipt authenticates a statement about the test; hiring, grading, disputes and work payouts were not exercised.",
        "This run does not wait for task timeouts or collect later refunds. The root remains immutable without recovery.",
        "Parent-chain security, classical TaskBoard administration, hardware custody and the opaque helper provenance remain outside the demonstrated boundary.",
      ],
    };
    return retained(join(outputDir, "report.json"), () => report, (value) => {
      assert.equal(value.version, VERSION); assert.equal(value.result, "passed"); assert.equal(value.run.id, run.id);
      assert.deepEqual(value.transactions, report.transactions); assert.deepEqual(value.tasks, report.tasks); assert.deepEqual(value.final, report.final);
    });
  });
}
