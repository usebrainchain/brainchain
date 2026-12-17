// Complete local SLH-DSA-SHA2-192s account flow through the pinned TaskBoard, with every signed action
// and every hostile input mined as a separate transaction under an explicit 12,000,000 gas limit.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, mkdir, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { ml_dsa65 } from "@noble/post-quantum/ml-dsa.js";
import { slh_dsa_shake_192s as shake } from "@noble/post-quantum/slh-dsa.js";
import { AbiCoder, Contract, Wallet, ZeroAddress, computeAddress, getAddress, getBytes, hexlify, id, keccak256, recoverAddress, toBeHex, toQuantity, toUtf8Bytes } from "ethers";
import { ROOT, VERIFIER_RUNTIME_HASH, build, dependencyRecord, normalizedRuntime, sourceRecord } from "./build.mjs";
import { ANVIL_SHA256, GAS_PRICE, OPENSSL_SHA256, TX_GAS_LIMIT, Tape, breakdown, createChain, frames, json, pinnedBinary, publicLabelWallet, refuseExisting, revertData, sha256, startNode } from "./lib/local.mjs";
import { MAX_CHAIN_STEPS, SIGNATURE_CONTEXT, SUITE, createSigner, verifySignature } from "./sdk/signer.mjs";
import { CONTEXT_HASH, INTENT_FIELDS, INTENT_TYPE, INTENT_TYPEHASH, SELECTORS, SUITE_ID, ZERO_HASH, accountInterface, authTuple, authorizeIntent, briefHashOf, grantTuple, intentDigest, postIntent, revokeAllIntent, revokeIntent, withdrawIntent } from "./sdk/intents.mjs";
import { receiptDigest, signReceipt, verifyReceipt } from "./sdk/receipts.mjs";
import { transcript } from "./reference/transcript.mjs";

const VERSION = "brainchain.local-slh-account.v3";
const RELAYER_LABEL = "brainchain.pq-slh-account.local-relayer.v1";
const CHAIN_ID = 31337n;
const FORK_CHAIN_ID = 274630n;
const GENESIS = Date.parse("2026-12-07T12:00:00Z") / 1000;
const UNIT = 1_000_000n;
const EXPIRY = BigInt(GENESIS + 86_400);
const DEADLINE = BigInt(GENESIS + 3_600);
const ML_SUITE_ID = id("ML-DSA-65");
const SHAKE_SUITE_ID = id("SLH-DSA-SHAKE-192s");
const ECDSA_SUITE_ID = id("ECDSA-secp256k1");
const NOBLE_SLH_SHA256 = "95c9292df4c2b371f6547d63ebe933d50c058f8068543285c665f4b54e14abe5";
const SHA256_PRECOMPILE = "0x0000000000000000000000000000000000000002";
const FORS_LEAVES = 17;
let phase = "inputs";

function flip(hex, byte, bit = 0) {
  const bytes = getBytes(hex).slice();
  bytes[byte] ^= 1 << bit;
  return hexlify(bytes);
}

async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: "string", default: "/tmp/brainchain-anvil-1.5.1/anvil" },
    openssl: { type: "string", default: "/opt/homebrew/opt/openssl@3/bin/openssl" },
    out: { type: "string", default: join(ROOT, "reports/account.json") },
    replay: { type: "string" },
  } });
  const output = resolve(values.out);
  const tapeOutput = output.replace(/\.json$/, "-transcript.json");
  assert.notEqual(tapeOutput, output);
  await refuseExisting(output);
  await refuseExisting(tapeOutput);
  assert(Number(process.versions.node.split(".")[0]) >= 24, "Node.js 24 or newer is required");

  let retained = null, retainedTape = null;
  if (values.replay) {
    retained = JSON.parse(await readFile(values.replay));
    assert.equal(retained.version, VERSION);
    assert.equal(retained.result, "passed");
    const tapeBytes = await readFile(join(dirname(values.replay), retained.transcript.file));
    assert.equal(sha256(tapeBytes), retained.transcript.sha256, "Retained transcript changed");
    retainedTape = JSON.parse(tapeBytes).items;
  }
  const sources = await sourceRecord(), dependencies = await dependencyRecord();
  if (retained) {
    assert.deepEqual(sources, retained.provenance.sources, "Sources differ from the retained run");
    assert.deepEqual(dependencies, retained.provenance.installedDependencies, "Installed dependencies differ from the retained run");
  }
  const anvil = await pinnedBinary(values.anvil, ANVIL_SHA256);
  const openssl = await pinnedBinary(values.openssl, OPENSSL_SHA256);
  const noblePath = fileURLToPath(import.meta.resolve("@noble/post-quantum/slh-dsa.js"));
  assert.equal(sha256(await readFile(noblePath)), NOBLE_SLH_SHA256);

  phase = "compilation";
  const compiled = await build();
  const artifact = name => { const found = compiled.find(c => c.name === name); assert(found, name); return found; };
  const accountArtifact = artifact("SlhAgentAccount");
  for (const name of ["authorize", "revoke", "revokeAll", "postTask", "withdraw"]) {
    assert.equal(accountArtifact.iface.getFunction(name).selector, accountInterface.getFunction(name).selector, `SDK ABI for ${name}`);
  }

  const temp = await mkdtemp(join(tmpdir(), "brainchain-slh-account-"));
  const tape = new Tape(retainedTape);
  const live = [];
  let node;
  try {
    phase = "local-node";
    node = await startNode(anvil.path, { chainId: CHAIN_ID, genesis: GENESIS, cwd: temp });
    const { provider } = node;
    const chain = await createChain({ provider, chainId: CHAIN_ID, genesis: GENESIS, relayerLabel: RELAYER_LABEL });
    const { relayer } = chain;
    const calibration = await chain.send("Cancun calldata calibration", ZeroAddress, "0x" + "ab".repeat(1024), { gasLimit: 100_000n });
    assert.equal(calibration.evidence.gasUsed, 37_384, "Cancun calldata pricing changed");
    const recipient = publicLabelWallet(`${RELAYER_LABEL}.recipient`).address;

    // Signers ---------------------------------------------------------------------------
    const signatures = [];
    async function slhSigner(role) {
      const signer = tape.replaying ? null : createSigner();
      if (signer) live.push(signer);
      const publicKey = await tape.take("publicKey", { role, suite: SUITE }, () => signer.publicKey);
      assert.equal(getBytes(publicKey).length, 48);
      return {
        role, suite: SUITE, signatureContext: SIGNATURE_CONTEXT, publicKey, keyHash: keccak256(publicKey),
        async signAsync(digest) {
          const { signature, signMs, attempts } = await tape.take("signature", { role, digest }, () => {
            const start = performance.now();
            const report = signer.signReport(digest);
            return { signature: report.signature, signMs: Math.round((performance.now() - start) * 10) / 10, attempts: report.attempts };
          });
          assert(verifySignature(publicKey, digest, signature), `${role} signature fails Noble verification`);
          const model = transcript(getBytes(publicKey), getBytes(signature), getBytes(digest), toUtf8Bytes(SIGNATURE_CONTEXT));
          assert.equal(model.valid, true);
          assert(model.chainSteps <= MAX_CHAIN_STEPS, `${role} signature walks ${model.chainSteps} steps`);
          signatures.push({ role, publicKey, digest, signature, signMs, attempts, chainSteps: model.chainSteps, tree: model.tree, leaf: model.leaf });
          return signature;
        },
      };
    }
    const owner = await slhSigner("owner"), session = await slhSigner("session"), worker = await slhSigner("worker");

    // Synchronous facade for receipts.mjs, which calls signer.sign(digest).
    async function signReceiptAsync(signer, input) {
      const pending = { ...signer };
      let digestSeen;
      pending.sign = digest => { digestSeen = digest; return "0x"; };
      const draft = signReceipt(pending, input);
      const signature = await signer.signAsync(digestSeen);
      return { ...draft, signature };
    }

    const foreign = {}, foreignSecrets = {};
    foreign.ml = await tape.take("foreignKey", { suite: "ML-DSA-65" }, () => {
      const pair = ml_dsa65.keygen(); live.push({ destroy: () => pair.secretKey.fill(0) });
      foreignSecrets.ml = pair.secretKey; return { publicKey: hexlify(pair.publicKey) };
    });
    foreign.shake = await tape.take("foreignKey", { suite: "SLH-DSA-SHAKE-192s" }, () => {
      const pair = shake.keygen(); live.push({ destroy: () => pair.secretKey.fill(0) });
      foreignSecrets.shake = pair.secretKey; return { publicKey: hexlify(pair.publicKey) };
    });
    const ecdsaWallet = tape.replaying ? null : Wallet.createRandom();
    foreign.ecdsa = await tape.take("foreignKey", { suite: "ECDSA-secp256k1" }, () => ({ publicKey: ecdsaWallet.signingKey.compressedPublicKey }));
    async function foreignSign(suite, digest) {
      return tape.take("foreignSignature", { suite, digest }, () => {
        if (suite === "ML-DSA-65") return hexlify(ml_dsa65.sign(getBytes(digest), foreignSecrets.ml));
        if (suite === "SLH-DSA-SHAKE-192s") return hexlify(shake.sign(getBytes(digest), foreignSecrets.shake, { context: toUtf8Bytes(SIGNATURE_CONTEXT) }));
        if (suite === "ECDSA-secp256k1") return ecdsaWallet.signingKey.sign(digest).serialized;
        throw new Error(suite);
      });
    }

    // Deployment ------------------------------------------------------------------------
    phase = "deployment";
    const deployments = [];
    async function deploy(name, args, label = `deploy ${name}`) {
      const a = artifact(name);
      const { receipt, evidence } = await chain.send(label, null, a.bytecode + a.iface.encodeDeploy(args).slice(2));
      const address = getAddress(receipt.contractAddress);
      const runtime = await provider.send("eth_getCode", [address, "latest"]);
      assert.equal(normalizedRuntime(runtime, a.immutableReferences), normalizedRuntime(a.runtime, a.immutableReferences));
      deployments.push({ label, name, address, gasUsed: evidence.gasUsed, calldata: evidence.calldata, runtimeCodeHash: keccak256(runtime), ...a.build });
      return new Contract(address, a.iface, provider);
    }
    const token = await deploy("RehearsalToken", []);
    const decisions = await deploy("DecisionLog", [relayer, relayer]);
    const models = await deploy("ModelRegistry", [relayer]);
    const config = [8000, 8000, 8000, 60, 604800, 300, 300, 300, UNIT];
    const board = await deploy("TaskBoard", [token.target, decisions.target, models.target, ZeroAddress, relayer, relayer, config]);
    const verifier = await deploy("SlhDsaSha2192sCapped", []);
    assert.equal(keccak256(await provider.getCode(verifier.target)), VERIFIER_RUNTIME_HASH);
    assert.equal(await verifier.MAX_CHAIN_STEPS(), BigInt(MAX_CHAIN_STEPS));
    // The uncapped prefix verifier only answers transcript() for the cross-check of roots below.
    const reference = await deploy("SlhDsaSha2192sPrefix", [], "deploy reference transcript verifier (uncapped, not used by the account)");
    const account = await deploy("SlhAgentAccount", [verifier.target, board.target, SUITE_ID, owner.keyHash]);
    assert.equal(await account.VERIFIER_RUNTIME_HASH(), keccak256(await provider.getCode(verifier.target)));
    assert.equal(await account.INTENT_TYPEHASH(), INTENT_TYPEHASH);
    assert.equal(await account.SUITE_ID(), SUITE_ID);
    assert.equal(await account.CONTEXT_HASH(), CONTEXT_HASH);
    assert.equal(await account.ownerSuite(), SUITE_ID);
    assert.equal(await account.chainId(), CHAIN_ID);
    assert.equal(getAddress(await account.token()), getAddress(token.target));
    const context = { chainId: CHAIN_ID, account: account.target, board: board.target, token: token.target, ownerKeyHash: owner.keyHash };
    await chain.send("fund local account", token.target, token.interface.encodeFunctionData("mint", [account.target, 100n * UNIT]));

    // Measurement helpers ---------------------------------------------------------------
    const grants = [];
    async function snapshot(target = account) {
      const state = {
        ownerNonce: String(await target.ownerNonce()), epoch: String(await target.authorizationEpoch()),
        accountBalance: String(await token.balanceOf(target.target)), boardBalance: String(await token.balanceOf(board.target)),
        recipientBalance: String(await token.balanceOf(recipient)), allowance: String(await token.allowance(target.target, board.target)),
        tasks: String(await board.count()), grants: [],
      };
      for (const grant of grants.filter(g => g.account === target.target)) {
        const d = await target.delegations(grant.id);
        state.grants.push([grant.id, d.suite, d.keyHash, String(d.spent), String(d.nonce), String(d.epoch), d.revoked]);
      }
      return state;
    }
    const roles = () => ({ board: board.target, token: token.target, account: account.target });
    const actions = [];
    const actionSignatures = new WeakMap();
    async function act(label, method, args, header, signer, { target = account, kind = "root" } = {}) {
      const intent = header.intent;
      const digest = intentDigest(intent);
      assert.equal(await target.hashIntent(INTENT_FIELDS.map(field => intent[field])), digest, `${label}: contract digest differs from SDK digest`);
      const signature = await signer.signAsync(digest);
      const data = target.interface.encodeFunctionData(method, [...args, authTuple(header, signer.publicKey, signature)]);
      const minimumGasLimit = Number(BigInt(await provider.send("eth_estimateGas", [{ from: relayer, to: target.target, data, gasPrice: toQuantity(GAS_PRICE) }])));
      const { evidence, receipt } = await chain.send(label, target.target, data);
      const trace = await chain.trace(evidence.transactionHash);
      assert(!trace.error);
      const split = breakdown(trace, evidence, { verifier: verifier.target, targets: roles() });
      const call = frames(trace).find(({ frame }) => frame.to?.toLowerCase() === verifier.target.toLowerCase()).frame;
      assert.equal(call.type, "STATICCALL");
      assert.equal(call.input, verifier.interface.encodeFunctionData("verifyDigest", [signer.publicKey, signature, digest]));
      assert.equal(verifier.interface.decodeFunctionResult("verifyDigest", call.output)[0], true);
      const steps = signatures.at(-1).chainSteps;
      // One SHA-256 precompile call per FORS leaf and per WOTS+ chain step: the walk the EVM made.
      const walkedSteps = frames(call).filter(({ frame }) => frame.to?.toLowerCase() === SHA256_PRECOMPILE).length - FORS_LEAVES;
      assert.equal(walkedSteps, steps, `${label}: EVM walked ${walkedSteps} steps, model ${steps}`);
      const record = { label, method, kind, signer: signer.role, digest, chainSteps: steps, walkedSteps, transactionHash: evidence.transactionHash,
        gasUsed: evidence.gasUsed, minimumGasLimit, signedGasLimit: evidence.signedGasLimit, headroom: evidence.signedGasLimit - evidence.gasUsed,
        calldata: evidence.calldata, ...split };
      assert.equal(signatures.at(-1).signature, signature);
      actionSignatures.set(record, signatures.at(-1));
      actions.push(record);
      console.log(json({ phase, label, gasUsed: evidence.gasUsed, minimumGasLimit, chainSteps: steps }).trim());
      return { data, receipt, signature, digest, evidence };
    }
    const rejections = [];
    const errorInterfaces = [account.interface, board.interface, token.interface];
    function decode(data) {
      if (data === "0x") return "empty revert";
      for (const iface of errorInterfaces) {
        try { const parsed = iface.parseError(data); if (parsed) return parsed.name; } catch { /* next */ }
      }
      return `unknown ${data.slice(0, 10)}`;
    }
    async function reject(label, category, expected, data, { target = account, note, signChainId } = {}) {
      const before = await snapshot(target);
      const { evidence } = await chain.send(label, target.target, data, { expectStatus: 0, signChainId });
      const trace = await chain.trace(evidence.transactionHash);
      const split = breakdown(trace, evidence, { verifier: verifier.target, targets: roles() });
      const outOfGas = /out of gas/i.test(split.verifierError ?? "") || /out of gas/i.test(trace.error ?? "");
      const observed = outOfGas ? "out of gas" : decode(revertData(trace));
      assert.equal(observed, expected, `${label}: observed ${observed}`);
      assert.deepEqual(await snapshot(target), before, `${label}: state changed`);
      const classification = !split.verifierCalled ? "precheck" : outOfGas ? "verification exhausted gas" : "full verification";
      rejections.push({ label, category, expected, observed, classification, gasUsed: evidence.gasUsed, executionGas: evidence.gasUsed - evidence.calldata.intrinsicGas, signedGasLimit: evidence.signedGasLimit,
        verificationGas: split.verificationGas, calldata: evidence.calldata, transactionHash: evidence.transactionHash, ...(note ? { note } : {}) });
      console.log(json({ phase, rejected: label, observed, gasUsed: evidence.gasUsed, classification }).trim());
    }
    const header = (intent, overrides = {}) => ({ suite: SUITE_ID, epoch: intent.epoch, nonce: intent.nonce, expiry: intent.expiry, intent, ...overrides });
    const rootHeader = async () => ({ suite: SUITE_ID, epoch: await account.authorizationEpoch(), nonce: await account.ownerNonce(), expiry: EXPIRY });
    const encode = (method, args, h, key, signature, target = account) => target.interface.encodeFunctionData(method, [...args, authTuple(h, key, signature)]);

    async function authorize(label, grant, target = account, ctx = context) {
      const h = { suite: SUITE_ID, epoch: await target.authorizationEpoch(), nonce: await target.ownerNonce(), expiry: EXPIRY };
      const intent = authorizeIntent(ctx, grant, h);
      const result = await act(label, "authorize", [grantTuple(grant)], header(intent), owner, { target });
      const event = result.receipt.logs.map(log => { try { return target.interface.parseLog(log); } catch { return null; } }).find(e => e?.name === "Authorized");
      assert.equal(event.args.id, result.digest, "Grant id must equal the authorize intent digest");
      grants.push({ id: result.digest, account: target.target, label });
      return { id: result.digest, data: result.data, intent };
    }
    function postArgs(grantId, task, spendCap) { return [grantId, [task.bounty, task.deadline, task.briefHash, task.briefURI], spendCap]; }
    function task(n, bounty) {
      return { bounty, deadline: DEADLINE, briefHash: briefHashOf(`local SLH request ${n}`), briefURI: `urn:brainchain:slh-account:request:${n}` };
    }
    async function prepare(grantId, t, spendCap, nonce, signer = session, ctx = context, target = account) {
      const epoch = await target.authorizationEpoch();
      const h = { suite: SUITE_ID, epoch, nonce, expiry: EXPIRY };
      const intent = postIntent(ctx, grantId, signer.keyHash, t, spendCap, h);
      const digest = intentDigest(intent);
      assert.equal(await target.hashIntent(INTENT_FIELDS.map(field => intent[field])), digest);
      return { t, spendCap, h, intent, digest, args: postArgs(grantId, t, spendCap) };
    }
    async function post(label, prepared) {
      const result = await act(label, "postTask", prepared.args, header(prepared.intent), session, { kind: "session" });
      const event = result.receipt.logs.map(log => { try { return account.interface.parseLog(log); } catch { return null; } }).find(e => e?.name === "Posted");
      const taskId = event.args.taskId, onBoard = await board.get(taskId);
      assert.equal(onBoard.poster, account.target); assert.equal(onBoard.bounty, prepared.t.bounty); assert.equal(onBoard.status, 1n);
      assert.equal(onBoard.briefHash, prepared.t.briefHash); assert.equal(await account.posted(taskId), prepared.args[0]);
      assert.equal(await token.allowance(account.target, board.target), 0n);
      return { ...result, taskId };
    }

    // 1. Root-signed session grant with caps, capped posts, worker receipt ----------------
    phase = "capped-session";
    const grant = { suite: SUITE_ID, keyHash: session.keyHash, perPostCap: 10n * UNIT, totalCap: 25n * UNIT, validAfter: BigInt(GENESIS), validUntil: EXPIRY };
    const g1 = await authorize("authorize first bounded session (root)", grant);
    const p1 = await prepare(g1.id, task(1, 10n * UNIT), 10n * UNIT, 0n);
    const first = await post("post first capped task (session, 10 of 25)", p1);

    const receiptInput = { chainId: String(CHAIN_ID), account: account.target, board: board.target, taskId: String(first.taskId), delegationId: g1.id,
      authorizationEpoch: "0", requestHash: p1.t.briefHash, resultHash: id("local SLH result 1"), resultURI: "urn:brainchain:slh-account:result:1", issuedAt: String(chain.state.timestamp) };
    const signedReceipt = await signReceiptAsync(worker, receiptInput);
    const expectedReceipt = { chainId: String(CHAIN_ID), account: account.target, board: board.target, taskId: String(first.taskId), delegationId: g1.id,
      authorizationEpoch: "0", requestHash: receiptInput.requestHash, resultHash: receiptInput.resultHash, signerKeyHash: worker.keyHash };
    assert.equal(verifyReceipt(signedReceipt, expectedReceipt), true);
    const receiptChecks = {
      inProcess: true,
      wrongWorkerRejected: verifyReceipt(signedReceipt, { ...expectedReceipt, signerKeyHash: session.keyHash }) === false,
      wrongTaskRejected: verifyReceipt(signedReceipt, { ...expectedReceipt, taskId: "2" }) === false,
      wrongEpochRejected: verifyReceipt(signedReceipt, { ...expectedReceipt, authorizationEpoch: "1" }) === false,
      wrongAccountRejected: verifyReceipt(signedReceipt, { ...expectedReceipt, account: board.target }) === false,
    };
    assert(Object.values(receiptChecks).every(Boolean));
    const fresh = spawnSync(process.execPath, [join(ROOT, "verify-receipt.mjs")], { input: json({ envelope: signedReceipt, expected: expectedReceipt }), encoding: "utf8", timeout: 60000 });
    assert.equal(fresh.status, 0, fresh.stderr);
    receiptChecks.freshProcess = JSON.parse(fresh.stdout).valid === true;
    const receiptDigestValue = receiptDigest(signedReceipt.receipt);
    assert.equal(await verifier.verifyDigest(worker.publicKey, signedReceipt.signature, receiptDigestValue), true);
    receiptChecks.evmVerifier = true;
    receiptChecks.evmVerifierGas = Number(await provider.estimateGas({ from: relayer, to: verifier.target, data: verifier.interface.encodeFunctionData("verifyDigest", [worker.publicKey, signedReceipt.signature, receiptDigestValue]) }));
    assert.equal(await verifier.verifyDigest(worker.publicKey, signedReceipt.signature, id("other receipt")), false);
    receiptChecks.evmWrongDigestRejected = true;

    // 2. Hostile inputs against a prepared, valid session intent ---------------------------
    phase = "hostile-session";
    const p2 = await prepare(g1.id, task(2, 8n * UNIT), 9n * UNIT, 1n);
    const s2 = await session.signAsync(p2.digest);
    const base = (overrides = {}) => {
      const t = { ...p2.t, ...(overrides.task ?? {}) };
      const h = { ...p2.h, ...(overrides.header ?? {}) };
      return encode("postTask", postArgs(overrides.grant ?? p2.args[0], t, overrides.spendCap ?? p2.spendCap), h, overrides.key ?? session.publicKey, overrides.signature ?? s2);
    };
    // Calldata mutations, original signature.
    await reject("session: unknown grant id", "mutated intent", "UnknownGrant", base({ grant: id("not a grant") }));
    await reject("session: bounty changed within caps", "mutated intent", "BadSignature", base({ task: { bounty: 9n * UNIT } }));
    await reject("session: deadline changed", "mutated intent", "BadSignature", base({ task: { deadline: DEADLINE + 1n } }));
    await reject("session: brief hash changed", "mutated intent", "BadSignature", base({ task: { briefHash: briefHashOf("other request") } }));
    await reject("session: brief URI changed", "mutated intent", "BadSignature", base({ task: { briefURI: "urn:brainchain:slh-account:request:other" } }));
    await reject("session: spend cap raised within caps", "mutated intent", "BadSignature", base({ spendCap: 10n * UNIT }));
    await reject("session: spend cap below bounty", "spending cap", "BadSpend", base({ spendCap: 7n * UNIT }));
    await reject("session: spend cap above per-post cap", "spending cap", "CapExceeded", base({ spendCap: 11n * UNIT }));
    await reject("session: expiry extended", "mutated intent", "BadSignature", base({ header: { expiry: EXPIRY + 1n } }));
    await reject("session: expiry already passed", "mutated intent", "Expired", base({ header: { expiry: BigInt(GENESIS) } }));
    await reject("session: future nonce", "replay", "BadNonce", base({ header: { nonce: 2n } }));
    await reject("session: future epoch", "replay", "StaleEpoch", base({ header: { epoch: 1n } }));
    // Derived fields: a genuine session signature over an intent that differs from the executed call in one field.
    const derived = [
      ["chainId", FORK_CHAIN_ID, "replay"], ["account", board.target, "replay"], ["epoch", 1n, "replay"], ["grant", id("other grant"), "mutated intent"],
      ["keyHash", owner.keyHash, "mutated intent"], ["nonce", 2n, "replay"], ["target", token.target, "mutated intent"], ["selector", SELECTORS.withdraw, "mutated intent"],
      ["argsHash", id("other arguments"), "mutated intent"], ["spendCap", 8n * UNIT, "mutated intent"], ["suite", SHAKE_SUITE_ID, "wrong suite"],
      ["context", id("other context"), "mutated intent"],
    ];
    assert.equal(rawDigest(p2.intent), p2.digest);
    for (const [field, value, category] of derived) {
      const signature = await session.signAsync(rawDigest({ ...p2.intent, [field]: value }));
      await reject(`session: signed ${field} differs from the executed call`, category, "BadSignature", base({ signature }));
    }
    const otherType = id(INTENT_TYPE.replace("BrainchainSlhIntentV1", "BrainchainSlhIntentV2"));
    await reject("session: signed under another intent type", "mutated intent", "BadSignature", base({ signature: await session.signAsync(rawDigest(p2.intent, otherType)) }));

    // Signature and key malformations.
    await reject("session: signature truncated by one byte", "malformed signature", "BadSignature", base({ signature: hexlify(getBytes(s2).slice(0, -1)) }));
    await reject("session: signature extended by one byte", "malformed signature", "BadSignature", base({ signature: s2 + "00" }));
    await reject("session: empty signature", "malformed signature", "BadSignature", base({ signature: "0x" }));
    for (const [byte, region] of [[0, "randomizer R"], [24, "first FORS secret"], [6143, "last FORS authentication node"], [6144, "first WOTS+ chain, layer 0"],
      [7368, "first XMSS authentication node, layer 0"], [12000, "WOTS+ chain, layer 4"], [16223, "last byte, layer 6 authentication path"]]) {
      await reject(`session: bit flip in ${region} (byte ${byte})`, "malformed signature", "BadSignature", base({ signature: flip(s2, byte, byte % 8) }));
    }
    await reject("session: root key presented for a session grant", "wrong key", "BadKey", base({ key: owner.publicKey }));
    await reject("session: key truncated to 47 bytes", "wrong key", "BadKey", base({ key: hexlify(getBytes(session.publicKey).slice(0, 47)) }));
    await reject("session: key extended to 49 bytes", "wrong key", "BadKey", base({ key: session.publicKey + "00" }));
    await reject("session: key bit flip", "wrong key", "BadKey", base({ key: flip(session.publicKey, 30) }));

    // Wrong-suite keys and classical signatures over the same digest.
    const mlSignature = await foreignSign("ML-DSA-65", p2.digest);
    const shakeSignature = await foreignSign("SLH-DSA-SHAKE-192s", p2.digest);
    const ecdsaSignature = await foreignSign("ECDSA-secp256k1", p2.digest);
    assert(ml_dsa65.verify(getBytes(mlSignature), getBytes(p2.digest), getBytes(foreign.ml.publicKey)));
    assert(shake.verify(getBytes(shakeSignature), getBytes(p2.digest), getBytes(foreign.shake.publicKey), { context: toUtf8Bytes(SIGNATURE_CONTEXT) }));
    assert.equal(recoverAddress(p2.digest, ecdsaSignature), computeAddress(foreign.ecdsa.publicKey));
    await reject("session: valid ML-DSA-65 signature with its suite id", "wrong suite", "UnsupportedSuite", base({ header: { suite: ML_SUITE_ID }, key: foreign.ml.publicKey, signature: mlSignature }));
    await reject("session: valid ML-DSA-65 signature labelled as SLH-DSA-SHA2-192s", "wrong suite", "BadKey", base({ key: foreign.ml.publicKey, signature: mlSignature }));
    await reject("session: valid SLH-DSA-SHAKE-192s signature with its suite id", "wrong suite", "UnsupportedSuite", base({ header: { suite: SHAKE_SUITE_ID }, key: foreign.shake.publicKey, signature: shakeSignature }));
    await reject("session: valid SLH-DSA-SHAKE-192s signature labelled as SHA2", "wrong suite", "BadKey", base({ key: foreign.shake.publicKey, signature: shakeSignature }));
    await reject("session: valid ECDSA signature with its suite id", "classical signature", "UnsupportedSuite", base({ header: { suite: ECDSA_SUITE_ID }, key: foreign.ecdsa.publicKey, signature: ecdsaSignature }));
    await reject("session: valid ECDSA signature labelled as SLH-DSA", "classical signature", "BadKey", base({ key: foreign.ecdsa.publicKey, signature: ecdsaSignature }));
    await reject("session: relayer submits without a proof", "classical signature", "UnsupportedSuite", base({ header: { suite: ZERO_HASH }, key: "0x", signature: "0x" }));

    // Malformed ABI lengths and offsets in otherwise valid calldata.
    const valid = base();
    const layout = abiLayout(valid);
    await reject("session: calldata truncated inside the signature", "malformed encoding", "empty revert", valid.slice(0, -128));
    await reject("session: signature length word set to 2^32", "malformed encoding", "empty revert", setWord(valid, layout.signatureLength, 1n << 32n));
    await reject("session: auth offset beyond calldata", "malformed encoding", "empty revert", setWord(valid, layout.authOffset, 1n << 40n));
    await reject("session: key length word set to 2^255", "malformed encoding", "empty revert", setWord(valid, layout.keyLength, 1n << 255n));
    await reject("session: nonce word with bit 64 set", "malformed encoding", "empty revert", setWord(valid, layout.nonce, (1n << 64n) | 1n));
    const trailing = valid + "ff".repeat(64);
    const trailingResult = await provider.call({ from: relayer, to: account.target, data: trailing, gasLimit: TX_GAS_LIMIT });
    const envelopeNotes = [{ label: "session: valid calldata with 64 trailing bytes", observedBy: "eth_call only; not mined",
      result: `accepted, task id ${account.interface.decodeFunctionResult("postTask", trailingResult)[0]}`,
      consequence: "The ABI decoder ignores trailing calldata, so envelope bytes are not unique. Replay protection comes from the nonce, not from calldata uniqueness." }];

    const second = await post("post second capped task (session, bounty 8, spend cap 9)", p2);

    // Over-cap, replay and prepared-but-unexecuted intents.
    const over = await prepare(g1.id, task(3, 11n * UNIT), 11n * UNIT, 2n);
    await reject("session: per-post cap (11 > 10)", "spending cap", "CapExceeded", encode("postTask", over.args, over.h, session.publicKey, s2));
    const overTotal = await prepare(g1.id, task(3, 7n * UNIT), 7n * UNIT, 2n);
    await reject("session: cumulative cap (19 spent, 7 > 6 remaining)", "spending cap", "CapExceeded", encode("postTask", overTotal.args, overTotal.h, session.publicKey, s2));
    await reject("session: executed first post replayed", "replay", "BadNonce", first.data);
    await reject("session: executed first post restated at the current nonce (cap precheck)", "replay", "CapExceeded",
      encode("postTask", p1.args, { ...p1.h, nonce: 2n }, session.publicKey, first.signature));
    assert.equal((await account.delegations(g1.id)).spent, 19n * UNIT);
    const p3 = await prepare(g1.id, task(3, UNIT), UNIT, 2n);
    const p3Data = encode("postTask", p3.args, p3.h, session.publicKey, await session.signAsync(p3.digest));
    const simulatedBefore = account.interface.decodeFunctionResult("postTask", await provider.call({ from: relayer, to: account.target, data: p3Data, gasLimit: TX_GAS_LIMIT }))[0];
    assert.equal(simulatedBefore, 3n);

    // 3. Revocation and epochs -----------------------------------------------------------
    phase = "revocation";
    let h = await rootHeader();
    await act("revoke first session (root)", "revoke", [g1.id], header(revokeIntent(context, g1.id, h)), owner);
    await reject("session: the same valid calldata after revocation", "replay", "GrantRevoked", p3Data);
    const g2 = await authorize("authorize second bounded session (root)", { ...grant, totalCap: 10n * UNIT });
    const p4 = await prepare(g2.id, task(4, UNIT), UNIT, 0n);
    const p4Data = encode("postTask", p4.args, p4.h, session.publicKey, await session.signAsync(p4.digest));
    assert.equal(account.interface.decodeFunctionResult("postTask", await provider.call({ from: relayer, to: account.target, data: p4Data, gasLimit: TX_GAS_LIMIT }))[0], 3n);
    h = await rootHeader();
    const epochAdvance = await act("advance authorization epoch (root revokeAll)", "revokeAll", [], header(revokeAllIntent(context, h)), owner);
    const epochAdvanceHeader = h;
    assert.equal(await account.authorizationEpoch(), 1n);
    await reject("session: prior-epoch calldata after revokeAll", "replay", "StaleEpoch", p4Data);
    const g3 = await authorize("authorize session in the new epoch (root)", { ...grant, totalCap: 10n * UNIT });
    const p5 = await prepare(g3.id, task(5, 10n * UNIT), 10n * UNIT, 0n);
    const third = await post("post capped task in the new epoch (session, 10 of 10)", p5);
    h = await rootHeader();
    const revokeThird = await act("revoke new-epoch session (root)", "revoke", [g3.id], header(revokeIntent(context, g3.id, h)), owner);

    // 4. Hostile root inputs against a prepared withdrawal ----------------------------------
    phase = "hostile-root";
    const liquid = await token.balanceOf(account.target);
    assert.equal(liquid, 72n * UNIT);
    const wh = await rootHeader();
    const wIntent = withdrawIntent(context, recipient, liquid, wh);
    const wDigest = intentDigest(wIntent);
    const ws = await owner.signAsync(wDigest);
    const w = (overrides = {}) => encode("withdraw", [overrides.to ?? recipient, overrides.amount ?? liquid], { ...wh, ...(overrides.header ?? {}) },
      overrides.key ?? owner.publicKey, overrides.signature ?? ws);
    const other = publicLabelWallet(`${RELAYER_LABEL}.other-recipient`).address;
    await reject("root: recipient changed", "mutated intent", "BadSignature", w({ to: other }));
    await reject("root: amount changed", "mutated intent", "BadSignature", w({ amount: liquid - 1n }));
    await reject("root: recipient is the account", "mutated intent", "BadRecipient", w({ to: account.target }));
    await reject("root: zero recipient", "mutated intent", "BadRecipient", w({ to: ZeroAddress }));
    await reject("root: zero amount", "spending cap", "BadSpend", w({ amount: 0n }));
    await reject("root: future nonce", "replay", "BadNonce", w({ header: { nonce: wh.nonce + 1n } }));
    await reject("root: prior epoch restated", "replay", "StaleEpoch", w({ header: { epoch: 0n } }));
    await reject("root: expiry extended", "mutated intent", "BadSignature", w({ header: { expiry: EXPIRY + 1n } }));
    await reject("root: session key and session signature", "wrong key", "BadKey", w({ key: session.publicKey, signature: await session.signAsync(wDigest) }));
    await reject("root: valid ML-DSA-65 signature with its suite id", "wrong suite", "UnsupportedSuite",
      w({ header: { suite: ML_SUITE_ID }, key: foreign.ml.publicKey, signature: await foreignSign("ML-DSA-65", wDigest) }));
    await reject("root: valid ECDSA signature with its suite id", "classical signature", "UnsupportedSuite",
      w({ header: { suite: ECDSA_SUITE_ID }, key: foreign.ecdsa.publicKey, signature: await foreignSign("ECDSA-secp256k1", wDigest) }));
    for (const [field, value, category] of [["chainId", FORK_CHAIN_ID, "replay"], ["account", board.target, "replay"], ["epoch", 0n, "replay"],
      ["target", account.target, "mutated intent"], ["spendCap", 0n, "mutated intent"], ["grant", g3.id, "mutated intent"]]) {
      await reject(`root: signed ${field} differs from the executed call`, category, "BadSignature", w({ signature: await owner.signAsync(rawDigest({ ...wIntent, [field]: value })) }));
    }
    await reject("root: executed revoke replayed", "replay", "GrantRevoked", revokeThird.data);
    await reject("root: executed authorization replayed", "replay", "BadNonce", g3.data);
    await reject("root: executed revokeAll restated at the current nonce and epoch", "replay", "BadSignature",
      encode("revokeAll", [], { ...epochAdvanceHeader, nonce: wh.nonce, epoch: wh.epoch }, owner.publicKey, epochAdvance.signature));
    const ah = await rootHeader();
    const spareGrant = { ...grant, totalCap: 10n * UNIT };
    const authorizeArgs = g => [grantTuple(g)];
    await reject("root: grant with ML-DSA-65 suite", "wrong suite", "UnsupportedSuite", encode("authorize", authorizeArgs({ ...spareGrant, suite: ML_SUITE_ID }), ah, owner.publicKey, ws));
    await reject("root: grant with SLH-DSA-SHAKE-192s suite", "wrong suite", "UnsupportedSuite", encode("authorize", authorizeArgs({ ...spareGrant, suite: SHAKE_SUITE_ID }), ah, owner.publicKey, ws));
    await reject("root: grant for the root key", "mutated intent", "BadGrant", encode("authorize", authorizeArgs({ ...spareGrant, keyHash: owner.keyHash }), ah, owner.publicKey, ws));
    await reject("root: grant total cap below per-post cap", "spending cap", "BadGrant", encode("authorize", authorizeArgs({ ...spareGrant, totalCap: UNIT }), ah, owner.publicKey, ws));
    const signedGrant = await owner.signAsync(intentDigest(authorizeIntent(context, spareGrant, ah)));
    await reject("root: grant caps changed after signing", "mutated intent", "BadSignature", encode("authorize", authorizeArgs({ ...spareGrant, totalCap: 11n * UNIT }), ah, owner.publicKey, signedGrant));
    await reject("root: grant key changed after signing", "mutated intent", "BadSignature", encode("authorize", authorizeArgs({ ...spareGrant, keyHash: worker.keyHash }), ah, owner.publicKey, signedGrant));
    await chain.setChainId(FORK_CHAIN_ID);
    await reject("root: valid withdrawal on a chain with another id", "replay", "UnsupportedChain", w(), { signChainId: FORK_CHAIN_ID });
    await chain.setChainId(CHAIN_ID);

    // Replay across accounts and a mislabelled suite, on a second account with the same root key.
    phase = "hostile-account";
    const secondAccount = await deploy("SlhAgentAccount", [verifier.target, board.target, SUITE_ID, owner.keyHash], "deploy second account with the same root key");
    const secondContext = { ...context, account: secondAccount.target };
    await reject("second account: first authorization replayed", "replay", "BadSignature", g1.data, { target: secondAccount });
    const shakeKeyHash = keccak256(foreign.shake.publicKey);
    await reject("second account: grant with SHAKE suite", "wrong suite", "UnsupportedSuite",
      encode("authorize", authorizeArgs({ ...spareGrant, suite: SHAKE_SUITE_ID, keyHash: shakeKeyHash }), { ...ah, epoch: 0n, nonce: 0n }, owner.publicKey, ws, secondAccount), { target: secondAccount });
    const mislabelled = await authorize("second account: root grants a SHAKE key labelled SHA2 (root)", { ...spareGrant, keyHash: shakeKeyHash }, secondAccount, secondContext);
    const sp = await prepare(mislabelled.id, task(9, UNIT), UNIT, 0n, { keyHash: shakeKeyHash }, secondContext, secondAccount);
    await reject("second account: valid SHAKE signature under the mislabelled grant", "wrong suite", "BadSignature",
      encode("postTask", sp.args, sp.h, foreign.shake.publicKey, await foreignSign("SLH-DSA-SHAKE-192s", sp.digest), secondAccount), { target: secondAccount,
        note: "The SHA2 verifier refuses a SHAKE signature; a mislabelled grant cannot select another algorithm." });

    // 5. Root withdrawal, deadline refunds, forwarding -----------------------------------
    phase = "settlement";
    await act("withdraw liquid balance (root, 72)", "withdraw", [recipient, liquid], header(wIntent), owner);
    assert.equal(await token.balanceOf(account.target), 0n);
    assert.equal(await token.balanceOf(board.target), 28n * UNIT);
    await chain.setTime(Number(DEADLINE) + 1);
    const refunds = [];
    for (const t of [first, second, third]) {
      const { evidence } = await chain.send(`finalize unfilled task ${t.taskId} after its deadline (any sender)`, board.target, board.interface.encodeFunctionData("finalize", [t.taskId]));
      assert.equal((await board.get(t.taskId)).status, 7n);
      refunds.push({ taskId: String(t.taskId), gasUsed: evidence.gasUsed, calldata: evidence.calldata, transactionHash: evidence.transactionHash });
    }
    assert.equal(await token.balanceOf(account.target), 28n * UNIT);
    h = await rootHeader();
    await act("forward deadline refunds (root withdraw, 28)", "withdraw", [recipient, 28n * UNIT], header(withdrawIntent(context, recipient, 28n * UNIT, h)), owner);

    const finalState = await snapshot();
    assert.equal(finalState.ownerNonce, "8");
    assert.equal(finalState.epoch, "1");
    assert.equal(finalState.accountBalance, "0");
    assert.equal(finalState.boardBalance, "0");
    assert.equal(finalState.allowance, "0");
    assert.equal(finalState.recipientBalance, String(100n * UNIT));
    assert.deepEqual(finalState.grants.map(g => g.slice(3)), [["19000000", "2", "0", true], ["0", "0", "0", false], ["10000000", "1", "1", true]]);
    assert.equal(verifyReceipt(signedReceipt, expectedReceipt), true, "A historical receipt remains cryptographically valid");

    // 6. Independent oracles -------------------------------------------------------------
    phase = "oracles";
    for (const item of signatures) {
      await writeFile(join(temp, "public.der"), Buffer.concat([Buffer.from("3040300b0609608648016503040316033100", "hex"), getBytes(item.publicKey)]));
      await writeFile(join(temp, "signature.bin"), getBytes(item.signature));
      await writeFile(join(temp, "message.bin"), getBytes(item.digest));
      const result = spawnSync(openssl.path, ["pkeyutl", "-verify", "-provider", "default", "-pubin", "-keyform", "DER", "-inkey", join(temp, "public.der"), "-rawin",
        "-in", join(temp, "message.bin"), "-sigfile", join(temp, "signature.bin"), "-pkeyopt", `hexcontext-string:${Buffer.from(SIGNATURE_CONTEXT).toString("hex")}`],
        { env: { PATH: process.env.PATH, LANG: "C", LC_ALL: "C" }, encoding: "utf8", timeout: 60000 });
      assert.equal(result.status, 0, result.stderr);
      assert(result.stdout.includes("Signature Verified Successfully"));
    }
    const evmTranscripts = [];
    for (const action of actions) {
      // The exact signature the action carried; a digest may be signed more than once.
      const item = actionSignatures.get(action);
      assert.equal(item.digest, action.digest);
      const onchain = await reference.transcript(item.publicKey, item.signature, item.digest, toUtf8Bytes(SIGNATURE_CONTEXT), { gasLimit: 30_000_000n });
      const model = transcript(getBytes(item.publicKey), getBytes(item.signature), getBytes(item.digest), toUtf8Bytes(SIGNATURE_CONTEXT));
      assert.equal(onchain.valid, true);
      assert.equal(Number(onchain.chainSteps), model.chainSteps);
      assert.deepEqual(onchain.roots.map(r => r.toLowerCase()), model.roots);
      assert.equal(onchain.forsRoot.toLowerCase(), model.forsRoot);
      assert.equal(action.walkedSteps, model.chainSteps);
      evmTranscripts.push({ label: action.label, chainSteps: model.chainSteps, cappedVerifierWalkedSteps: action.walkedSteps, forsRoot: model.forsRoot, finalRoot: model.roots[6] });
    }
    assert.deepEqual(await sourceRecord(), sources, "Sources changed during the run");
    assert.deepEqual(await dependencyRecord(), dependencies, "Dependencies changed during the run");

    // Report -------------------------------------------------------------------------------
    const tapeItems = tape.finish();
    const tapeJson = json({ version: `${VERSION}.transcript`, items: tapeItems });
    const classes = {};
    for (const r of rejections) (classes[r.classification] ??= []).push(r.gasUsed);
    const summary = {
      signedActions: actions.length, maximumActionGas: Math.max(...actions.map(a => a.gasUsed)), minimumHeadroom: Math.min(...actions.map(a => a.headroom)),
      maximumMinimumGasLimit: Math.max(...actions.map(a => a.minimumGasLimit)), actionChainSteps: [Math.min(...actions.map(a => a.chainSteps)), Math.max(...actions.map(a => a.chainSteps))],
      rejections: rejections.length,
      rejectionClasses: Object.fromEntries(Object.entries(classes).map(([k, v]) => [k, { count: v.length, minGas: Math.min(...v), maxGas: Math.max(...v) }])),
      allUnder12M: [...actions.map(a => a.gasUsed), ...rejections.map(r => r.gasUsed)].every(g => g < 12_000_000),
      signatures: signatures.length, medianSlhSignMs: median(signatures.map(s => s.signMs)),
      maxSignatureSteps: Math.max(...signatures.map(s => s.chainSteps)), maxSigningAttempts: Math.max(...signatures.map(s => s.attempts)),
    };
    const report = {
      version: VERSION, recordedAt: new Date().toISOString(), result: "passed", suite: SUITE, signatureContext: SIGNATURE_CONTEXT,
      profile: { chainId: String(CHAIN_ID), hardfork: "Cancun", transactionGasLimit: Number(TX_GAS_LIMIT), blockGasLimit: 30_000_000, gasPrice: String(GAS_PRICE),
        genesisTimestamp: GENESIS, publicNetwork: false, node: "nonforked loopback Anvil 1.5.1" },
      provenance: { sources, installedDependencies: dependencies, anvilSha256: anvil.sha256, opensslSha256: openssl.sha256, nobleSlhSha256: NOBLE_SLH_SHA256,
        allEnumeratedBytesPreserved: true },
      transcript: { file: basename(tapeOutput), sha256: sha256(tapeJson), items: tapeItems.length },
      intent: { type: INTENT_TYPE, typehash: INTENT_TYPEHASH, suiteId: SUITE_ID, contextHash: CONTEXT_HASH, encodedBytes: 448,
        fields: ["typehash", "suite", "context", "chainId", "account", "epoch", "grant", "keyHash", "nonce", "expiry", "target", "selector", "argsHash", "spendCap"] },
      relayer: { address: relayer, keyDerivation: `keccak256("${RELAYER_LABEL}")`, authority: "none; the account never reads msg.sender" }, recipient,
      transactions: chain.transactions, publicKeys: { owner: owner.publicKey, session: session.publicKey, worker: worker.publicKey, foreign: { mlDsa65: foreign.ml.publicKey, slhDsaShake192s: foreign.shake.publicKey, ecdsaSecp256k1: foreign.ecdsa.publicKey } },
      deployments, actions, refunds, rejections, envelopeNotes,
      receipt: { envelope: signedReceipt, expected: expectedReceipt, checks: receiptChecks, remainsHistoricallyValidAfterRevocation: true },
      evmTranscripts, signatures: signatures.map(({ role, digest, signMs, attempts, chainSteps, tree, leaf }) => ({ role, digest, signMs, attempts, chainSteps, tree, leaf })),
      finalState, summary,
      limitations: [
        "Local experiment on a nonforked Anvil node. No public RPC, operational key, testnet or mainnet transaction.",
        "Gas is Cancun execution gas on Anvil. Nitro parent-chain data fees are not included.",
        "Sampled signatures do not bound every valid signature; the verifier's 3,300-step cap does, and the separate bound report measures every action at it.",
        "Receipts authenticate statements and expected identities, not correctness, current authorization or payment.",
        "Machine-checked proofs cover only what the plan's proof gate lists as proved; the remaining obligations are listed there.",
        "Only caller-held secret buffers are cleared; process-wide memory erasure is not claimed.",
      ],
    };
    if (retained) {
      for (const field of ["transactions", "actions", "rejections", "deployments", "refunds", "finalState", "evmTranscripts", "signatures", "receipt", "summary", "envelopeNotes"]) {
        assert.deepEqual(JSON.parse(json(report[field])), retained[field], `Replay differs in ${field}`);
      }
    }
    await mkdir(dirname(output), { recursive: true });
    await writeFile(tapeOutput, tapeJson, { flag: "wx" });
    await writeFile(output, json(report), { flag: "wx" });
    console.log(json({ result: "passed", ...summary, reportSha256: sha256(json(report)), transcriptSha256: report.transcript.sha256 }).trim());
  } finally {
    for (const item of live) item.destroy?.();
    await node?.stop();
    await rm(temp, { recursive: true, force: true });
  }
}

const INTENT_TYPES = ["bytes32", "bytes32", "bytes32", "uint256", "address", "uint64", "bytes32", "bytes32", "uint64", "uint64", "address", "bytes4", "bytes32", "uint256"];

/** Raw canonical digest without SDK validation, for signing deliberately non-canonical hostile intents. */
function rawDigest(fields, typehash = INTENT_TYPEHASH) {
  return keccak256(AbiCoder.defaultAbiCoder().encode(INTENT_TYPES, [typehash, ...INTENT_FIELDS.map(field => fields[field])]));
}

function word(data, offset) {
  return BigInt("0x" + data.slice(2 + offset * 2, 2 + (offset + 32) * 2));
}

function setWord(data, offset, value) {
  return data.slice(0, 2 + offset * 2) + toBeHex(value, 32).slice(2) + data.slice(2 + (offset + 32) * 2);
}

/** Byte offsets in postTask calldata: head words id, task offset, spendCap, auth offset. */
function abiLayout(data) {
  const authOffset = 4 + 3 * 32;
  const auth = 4 + Number(word(data, authOffset));
  const keyLength = auth + Number(word(data, auth + 4 * 32));
  const signatureLength = auth + Number(word(data, auth + 5 * 32));
  assert.equal(word(data, keyLength), 48n);
  assert.equal(word(data, signatureLength), 16224n);
  return { authOffset, nonce: auth + 2 * 32, keyLength, signatureLength };
}

function median(values) {
  const sorted = [...values].sort((a, b) => a - b);
  return sorted.length % 2 ? sorted[(sorted.length - 1) / 2] : (sorted[sorted.length / 2 - 1] + sorted[sorted.length / 2]) / 2;
}

main().catch(error => { console.error(`[${phase}] ${String(error.stack ?? error.message).replaceAll(ROOT, "$PQ_SLH_ACCOUNT")}`); process.exitCode = 1; });
