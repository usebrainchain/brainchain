import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { randomBytes } from "node:crypto";
import { once } from "node:events";
import { copyFile, mkdir, mkdtemp, rm } from "node:fs/promises";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { setTimeout as delay } from "node:timers/promises";
import { JsonRpcProvider, Wallet, ZeroAddress, getAddress, id, keccak256, parseEther, toQuantity, toUtf8Bytes } from "ethers";
import { createKeystore, readKeystore } from "../sdk/keystore.mjs";
import { authorizeDigest, postDigest, revokeDigest, withdrawDigest } from "../sdk/intents.mjs";
import { signReceipt, verifyReceipt } from "../sdk/receipts.mjs";
import { CONTEXT_VERSION, REQUEST_VERSION, signIntent, verifyIntent } from "../sdk/requests.mjs";
import { assertSourceUnchanged, sourceRecord } from "../sdk/provenance.mjs";
import { prepareRelay, TESTNET_LIMITS } from "../sdk/relay.mjs";
import { withDeploymentJournal } from "../sdk/deployment-journal.mjs";
import { runExercise } from "../sdk/exercise.mjs";
import { CHAIN_ID, CORE_REVISION, HELPER_HASH, ROOT, artifact, build, compilerProfile, deployContract, deployJournaledStack, writeReport } from "./deploy.mjs";

async function unusedPort() {
  const server = createServer();
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  const { port } = server.address();
  await new Promise((resolve, reject) => server.close((error) => error ? reject(error) : resolve()));
  return port;
}

async function main() {
  if (process.argv.length !== 2) throw new Error("Usage: node scripts/rehearse.mjs; the rehearsal never accepts a remote endpoint or live key");
  const prototypeSource = await sourceRecord();
  build();
  execFileSync(process.execPath, ["scripts/check-upstream.mjs"], { cwd: ROOT, stdio: "inherit" });
  const port = await unusedPort();
  const keys = await mkdtemp(join(tmpdir(), "brainchain-pq-rehearsal-"));
  const password = randomBytes(32);
  const node = spawn("anvil", ["--host", "127.0.0.1", "--port", String(port), "--chain-id", CHAIN_ID.toString(), "--hardfork", "cancun", "--gas-price", "100000000", "--base-fee", "100000000", "--no-priority-fee", "--accounts", "0", "--silent"], { cwd: ROOT, stdio: ["ignore", "pipe", "pipe"] });
  let diagnostics = "";
  let spawnError;
  node.on("error", (error) => { spawnError = error; });
  for (const stream of [node.stdout, node.stderr]) stream.on("data", (chunk) => { diagnostics = (diagnostics + chunk).slice(-4000); });
  const provider = new JsonRpcProvider(`http://127.0.0.1:${port}`, undefined, { batchMaxCount: 1, cacheTimeout: -1 });
  provider.pollingInterval = 100;
  let owner, session, worker;
  try {
    let ready = false;
    for (let attempt = 0; attempt < 100; ++attempt) {
      if (spawnError) throw spawnError;
      if (node.exitCode !== null) throw new Error(`Anvil exited during startup: ${diagnostics}`);
      try {
        const response = await fetch(`http://127.0.0.1:${port}`, {
          method: "POST", headers: { "content-type": "application/json" },
          body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }), signal: AbortSignal.timeout(500),
        });
        const chain = await response.json();
        assert.equal(BigInt(chain.result), CHAIN_ID);
        ready = true;
        break;
      } catch (error) {
        if (error.code === "ERR_ASSERTION") throw error;
        await delay(100);
      }
    }
    assert.equal(ready, true, "Anvil did not become ready");

    const wallet = Wallet.createRandom().connect(provider);
    const relayer = wallet;
    await provider.send("anvil_setBalance", [wallet.address, toQuantity(parseEther("100"))]);
    const rootPath = join(keys, "root.json");
    const backupPath = join(keys, "backup", "root.json");
    const rootIdentity = await createKeystore(rootPath, password);
    await mkdir(join(keys, "backup"), { mode: 0o700 });
    await copyFile(rootPath, backupPath);
    await rm(rootPath);
    owner = await readKeystore(backupPath, password);
    assert.equal(owner.keyHash, rootIdentity.keyHash);
    await createKeystore(join(keys, "session.json"), password);
    await createKeystore(join(keys, "worker.json"), password);
    session = await readKeystore(join(keys, "session.json"), password);
    worker = await readKeystore(join(keys, "worker.json"), password);
    const recipient = Wallet.createRandom().address;
    const token = await deployContract("RehearsalToken", [], relayer, "RehearsalContracts");
    const decisions = await deployContract("DecisionLog", [wallet.address, wallet.address], relayer);
    const models = await deployContract("ModelRegistry", [wallet.address], relayer);
    const unit = 1_000_000n;
    const config = [8000, 8000, 8000, 60, 604800, 300, 300, 300, unit];
    const board = await deployContract("TaskBoard", [token.manifest.address, decisions.manifest.address, models.manifest.address, ZeroAddress, wallet.address, wallet.address, config], relayer);
    const plan = {
      mode: "dry-run", chainId: CHAIN_ID.toString(), board: board.manifest.address, token: token.manifest.address,
      owner: { publicKey: owner.publicKey, publicKeyHash: owner.publicKeyHash, expandedKeyHash: owner.keyHash },
      prototypeSource, compiler: compilerProfile(await artifact("PQAgentAccount")), helperRuntimeCodeHash: HELPER_HASH,
      creationCodeHashes: { account: keccak256((await artifact("PQAgentAccount")).bytecode.object), verifier: keccak256((await artifact("PQVerifier")).bytecode.object) },
    };
    const stack = await deployJournaledStack(wallet, plan, join(keys, "deployments.json"));
    const nonceAfterDeployment = await provider.send("eth_getTransactionCount", [wallet.address, "pending"]);
    const resumed = await deployJournaledStack(wallet, plan, join(keys, "deployments.json"));
    assert.equal(resumed.manifest.account.address, stack.manifest.account.address);
    assert.equal(await provider.send("eth_getTransactionCount", [wallet.address, "pending"]), nonceAfterDeployment, "Resuming a verified deployment must not send transactions");
    const account = stack.account;
    const context = { chainId: CHAIN_ID, account: stack.manifest.account.address, board: board.manifest.address, token: token.manifest.address };
    const trusted = { version: CONTEXT_VERSION, suite: "ML-DSA-65", ...context, chainId: CHAIN_ID.toString(), ownerKeyHash: owner.keyHash };
    const transactions = [];
    const actionIdentity = {
      chainId: CHAIN_ID.toString(), relayer: wallet.address, ownerKeyHash: owner.keyHash, board: context.board, token: context.token,
      sourceHash: prototypeSource.sha256, sourceRevision: prototypeSource.revision,
      profileHash: keccak256(toUtf8Bytes(JSON.stringify({ account: context.account, codeHashes: stack.manifest.verification.codeHashes, limits: TESTNET_LIMITS }))),
    };
    async function journaled(label, name, to, data, expectedRuntimeHash) {
      const result = await withDeploymentJournal(join(keys, "actions.json"), actionIdentity, (journal) =>
        journal.submit({ name, signer: wallet, to, data, expectedRuntimeHash, limits: TESTNET_LIMITS }));
      transactions.push({ label, hash: result.transactionHash, blockNumber: result.blockNumber, gasUsed: result.gasUsed });
      return result;
    }
    async function relayIntent(label, envelope) {
      await prepareRelay(provider, envelope, trusted, stack.manifest, wallet.address);
      return journaled(label, "intent-" + envelope.digest.slice(2), envelope.transaction.to, envelope.transaction.data, stack.manifest.verification.codeHashes.account);
    }
    async function mined(label, pending) {
      const tx = await pending;
      const receipt = await tx.wait();
      assert.equal(receipt.status, 1, `${label} failed`);
      transactions.push({ label, hash: receipt.hash, blockNumber: receipt.blockNumber, gasUsed: receipt.gasUsed.toString() });
      return receipt;
    }
    async function signedAction(signer, action, parameters, contractDigest) {
      const request = JSON.parse(JSON.stringify({ version: REQUEST_VERSION, suite: "ML-DSA-65", context, action, parameters }, (_, value) => typeof value === "bigint" ? value.toString() : value));
      const envelope = signIntent(signer, request, trusted);
      assert.equal(await contractDigest, envelope.digest, "Local intent digest differs from the deployed account");
      verifyIntent(envelope, trusted);
      const decoded = account.interface.parseTransaction(envelope.transaction);
      assert.ok(decoded, "Offline calldata must decode with the compiled contract ABI");
      return envelope;
    }
    const rejections = [];
    async function rejected(label, reason, operation) {
      await assert.rejects(operation, (error) => {
        assert.equal(account.interface.parseError(error.data)?.name, reason, label);
        return true;
      });
      rejections.push({ label, reason, observedBy: "eth_call against the real deployed account and verifier" });
    }

    await mined("fund account with fixture token", token.contract.mint(context.account, 1000n * unit));
    const now = BigInt((await provider.getBlock("latest")).timestamp);
    const expiry = now + 3600n;
    const grant = { keyHash: session.keyHash, perPostCap: 100n * unit, totalCap: 250n * unit, validAfter: now, validUntil: now + 7200n };
    const delegationId = authorizeDigest(context, grant, 0n, expiry);
    const authorization = await signedAction(owner, "authorize", { grant, nonce: 0n, expiry }, account.authorizeDigest(grant, 0n, expiry));
    const ownerSignature = authorization.signature;
    await rejected("altered grant with original root signature", "BadSignature", () => account.authorize.staticCall(
      { ...grant, totalCap: 251n * unit }, 0n, expiry, owner.expandedKey, ownerSignature,
    ));
    await rejected("classical ECDSA root authorization", "BadSignature", () => account.authorize.staticCall(
      grant, 0n, expiry, owner.expandedKey, wallet.signingKey.sign(delegationId).serialized,
    ));
    assert.equal(await account.ownerNonce(), 0n);
    await relayIntent("authorize bounded PQ session", authorization);
    trusted.delegation = { id: delegationId, keyHash: session.keyHash };

    async function preparePost(bounty, nonce) {
      const post = { id: delegationId, bounty, deadline: now + 3600n, briefHash: id(`rehearsal request ${nonce}`), briefURI: `urn:brainchain:rehearsal:request:${nonce}`, nonce, expiry };
      const digest = postDigest(context, post);
      const envelope = await signedAction(session, "post", post, account.postDigest(post.id, bounty, post.deadline, post.briefHash, post.briefURI, nonce, expiry));
      assert.equal(envelope.digest, digest);
      return { post, digest, envelope, args: [post.id, bounty, post.deadline, post.briefHash, post.briefURI, nonce, expiry, session.expandedKey, envelope.signature] };
    }
    const overPostCap = await preparePost(101n * unit, 0n);
    await rejected("per-post cap", "CapExceeded", () => account.postTask.staticCall(...overPostCap.args));

    const first = await preparePost(100n * unit, 0n);
    const changedHash = [...first.args];
    changedHash[3] = id("unauthorized changed brief");
    await rejected("altered brief hash with original session signature", "BadSignature", () => account.postTask.staticCall(...changedHash));
    const changedURI = [...first.args];
    changedURI[4] = "urn:brainchain:rehearsal:unauthorized-brief";
    await rejected("altered brief URI with original session signature", "BadSignature", () => account.postTask.staticCall(...changedURI));
    const classicalPost = [...first.args];
    classicalPost[8] = wallet.signingKey.sign(first.digest).serialized;
    await rejected("classical ECDSA session authorization", "BadSignature", () => account.postTask.staticCall(...classicalPost));
    const beforePosting = await account.delegations(delegationId);
    assert.equal(beforePosting.spent, 0n);
    assert.equal(beforePosting.nonce, 0n);
    assert.equal(await token.contract.balanceOf(context.account), 1000n * unit);
    await relayIntent("post first task with real ML-DSA-65 signature", first.envelope);
    assert.equal(await board.contract.count(), 1n);
    const task = await board.contract.get(1n);
    assert.equal(getAddress(task.poster), getAddress(context.account));
    assert.equal(task.bounty, 100n * unit);
    assert.equal(task.briefHash, first.post.briefHash);
    assert.equal(await account.posted(1n), delegationId);
    assert.equal(await token.contract.allowance(context.account, context.board), 0n);
    await rejected("post replay", "BadNonce", () => account.postTask.staticCall(...first.args));

    const second = await preparePost(100n * unit, 1n);
    await relayIntent("post second task within cumulative cap", second.envelope);
    const overTotalCap = await preparePost(51n * unit, 2n);
    await rejected("cumulative cap", "CapExceeded", () => account.postTask.staticCall(...overTotalCap.args));
    const usage = await account.delegations(delegationId);
    assert.equal(usage.spent, 200n * unit);
    assert.equal(usage.nonce, 2n);

    const expectedReceipt = {
      chainId: CHAIN_ID.toString(), account: context.account, board: context.board, taskId: "1", delegationId,
      requestHash: first.post.briefHash, resultHash: id("independent worker rehearsal result"), signerKeyHash: worker.publicKeyHash,
    };
    const envelope = signReceipt(worker, { ...expectedReceipt, resultURI: "urn:brainchain:rehearsal:result:1", issuedAt: now.toString() });
    assert.equal(verifyReceipt(envelope, expectedReceipt), true);
    assert.equal(verifyReceipt(envelope, { ...expectedReceipt, taskId: "2" }), false);
    assert.equal(verifyReceipt(envelope, { ...expectedReceipt, signerKeyHash: keccak256(owner.publicKey) }), false);
    await writeReport("work-receipt.json", envelope);
    await writeReport("receipt-context.json", expectedReceipt);
    execFileSync(process.execPath, ["scripts/verify-receipt.mjs", "reports/work-receipt.json", "reports/receipt-context.json"], { cwd: ROOT, stdio: "inherit" });

    const afterRevocation = await preparePost(10n * unit, 2n);
    assert.equal(await account.postTask.staticCall(...afterRevocation.args), 3n);
    const revocation = revokeDigest(context, delegationId, 1n, expiry);
    const revokeEnvelope = await signedAction(owner, "revoke", { id: delegationId, nonce: 1n, expiry }, account.revokeDigest(delegationId, 1n, expiry));
    assert.equal(revokeEnvelope.digest, revocation);
    await relayIntent("revoke session with PQ root", revokeEnvelope);
    await rejected("previously valid session after revocation", "GrantRevoked", () => account.postTask.staticCall(...afterRevocation.args));
    assert.equal(await board.contract.count(), 2n);
    assert.equal(await token.contract.balanceOf(context.board), 200n * unit);
    assert.equal((await account.delegations(delegationId)).revoked, true);

    const withdrawal = withdrawDigest(context, recipient, 800n * unit, 2n, expiry);
    const withdrawalEnvelope = await signedAction(owner, "withdraw", { to: recipient, amount: 800n * unit, nonce: 2n, expiry }, account.withdrawDigest(recipient, 800n * unit, 2n, expiry));
    assert.equal(withdrawalEnvelope.digest, withdrawal);
    await relayIntent("withdraw unspent funds with PQ root", withdrawalEnvelope);
    assert.equal(await token.contract.balanceOf(context.account), 0n);
    assert.equal(await token.contract.balanceOf(recipient), 800n * unit);
    assert.equal(await account.ownerNonce(), 3n);

    await provider.send("evm_setNextBlockTimestamp", [Number(now + 3601n)]);
    await provider.send("evm_mine", []);
    await journaled("finalize first unfilled task and refund its original poster", "refund-first", context.board, board.contract.interface.encodeFunctionData("finalize", [1n]), stack.manifest.verification.codeHashes.board);
    await journaled("finalize second unfilled task and refund its original poster", "refund-second", context.board, board.contract.interface.encodeFunctionData("finalize", [2n]), stack.manifest.verification.codeHashes.board);
    assert.equal(await token.contract.balanceOf(context.account), 200n * unit);
    assert.equal(await token.contract.balanceOf(context.board), 0n);
    assert.equal((await account.delegations(delegationId)).spent, 200n * unit);
    assert.equal((await account.delegations(delegationId)).revoked, true);
    const refundExpiry = now + 7200n;
    const refundEnvelope = await signedAction(owner, "withdraw", { to: recipient, amount: 200n * unit, nonce: 3n, expiry: refundExpiry }, account.withdrawDigest(recipient, 200n * unit, 3n, refundExpiry));
    await relayIntent("withdraw later refunds with restored PQ root", refundEnvelope);
    assert.equal(await token.contract.balanceOf(context.account), 0n);
    assert.equal(await token.contract.balanceOf(recipient), 1000n * unit);
    assert.equal(await account.ownerNonce(), 4n);

    const runnerStack = await deployJournaledStack(wallet, plan, join(keys, "runner-deployments.json"));
    await mined("mint faucet-sized fixture balance for runner", token.contract.mint(wallet.address, 100n * unit));
    const runnerOptions = {
      provider, manifest: runnerStack.manifest, owner, session, worker, relayer: wallet,
      outputDir: join(keys, "runner"), journalPath: join(keys, "runner-actions.json"), prototypeSource,
      environment: "isolated local Anvil; no public-chain broadcast",
    };
    const runnerReport = await runExercise(runnerOptions);
    assert.equal(runnerReport.result, "passed");
    assert.equal(runnerReport.tasks.length, 2);
    assert.equal(runnerReport.tasks[0].taskId, "3");
    assert.equal(runnerReport.tasks[1].taskId, "4");
    const nonceAfterExercise = await provider.send("eth_getTransactionCount", [wallet.address, "pending"]);
    const repeatedExercise = await runExercise(runnerOptions);
    assert.deepEqual(repeatedExercise, runnerReport);
    assert.equal(await provider.send("eth_getTransactionCount", [wallet.address, "pending"]), nonceAfterExercise, "A completed exercise must resume without additional transactions");

    await assertSourceUnchanged(prototypeSource);
    await writeReport("rehearsal.json", {
      result: "passed", recordedAt: new Date().toISOString(), environment: "isolated ephemeral local Anvil; no public-chain broadcast", chainId: CHAIN_ID.toString(),
      compiler: compilerProfile(await artifact("PQAgentAccount")), algorithm: "FIPS 204 ML-DSA-65",
      prototypeSource,
      coreSource: { repository: "https://github.com/usebrainchain/brainchain", revision: CORE_REVISION },
      contracts: { ...stack.manifest, taskBoard: board.manifest, token: token.manifest, decisionLog: decisions.manifest, modelRegistry: models.manifest },
      delegation: { id: delegationId, sessionPublicKeyHash: keccak256(session.publicKey), expandedKeyHash: session.keyHash, ...grant, spent: usage.spent, successfulPosts: 2, revoked: true },
      transactions, rejections,
      receipt: { envelope, expectedContext: expectedReceipt, verifiedInFreshProcess: true, differentTaskRejected: true, wrongWorkerRejected: true },
      withdrawal: { recipient, amount: 800n * unit, accountBalanceAfter: "0", escrowRemaining: 200n * unit },
      custody: { encryptedKeys: ["root", "session", "worker"], rootRestoredFromBackupAfterOriginalRemoved: true, originalIdentityMatched: true, temporaryKeys: true, productionCustody: false },
      offlineIntents: { actions: ["authorize", "post", "revoke", "withdraw"], locallyEncodedTransactionsMined: true, contractDigestMatches: true },
      deploymentRecovery: { resumedWithoutAdditionalTransactions: true, runtimeVerifiedAgainstLocalBuild: true, journaledActions: true },
      publicRunnerRehearsal: { environment: runnerOptions.environment, result: runnerReport.result, account: runnerStack.manifest.account.address, taskIds: runnerReport.tasks.map((task) => task.taskId), resumedWithoutAdditionalTransactions: true, final: runnerReport.final },
      refunds: { finalizedTasks: ["1", "2"], returnedToOriginalAccount: 200n * unit, withdrawnAfterRefund: 200n * unit, grantSpentAfterRefund: 200n * unit, revokedAfterRefund: true, escrowRemaining: "0", accountBalanceAfter: "0", recipientBalanceAfter: 1000n * unit },
      limitations: [
        "Actual pinned TaskBoard posting, escrow and unfilled-task timeout refunds were exercised with a mintable test token; hiring, grading, disputes and work payouts were not exercised.",
        "Worker receipt is independently verified off chain; it does not assert an on-chain hire, grade or payout.",
        "Negative policy checks were observed through eth_call, not mined failed transactions.",
        "Parent-chain security, classical TaskBoard authorities, hardware custody and production operational security are outside this rehearsal.",
        "The account cannot invoke the TaskBoard poster-only grade-bar, dispute or appeal actions.",
        "Verifier is unaudited; its pinned Keccak helper core lacks the original source generator.",
      ],
    });
    console.log("Rehearsal passed: restored encrypted root, offline ML-DSA-65 intents, TaskBoard escrow, caps, receipt, revocation, timeout refunds and withdrawal. Report: reports/rehearsal.json");
  } finally {
    owner?.destroy();
    session?.destroy();
    worker?.destroy();
    password.fill(0);
    try {
      await rm(keys, { recursive: true, force: true });
    } finally {
      provider.destroy();
      if (node.exitCode === null && !spawnError) {
        node.kill("SIGTERM");
        await Promise.race([once(node, "exit"), delay(2000)]);
        if (node.exitCode === null) node.kill("SIGKILL");
      }
    }
  }
}

main().catch((error) => { console.error(error.shortMessage || error.message); process.exitCode = 1; });
