// Worst-case cost of every account action under the capped verifier, which refuses any signature whose
// seven layers would walk more than MAX_CHAIN_STEPS (3,300) WOTS+ chain steps.
//
// 1. The analytic bound and exact step distribution, with the cap.
// 2. For each signed action (authorize, post, withdraw, revoke, revokeAll), three transactions mined at
//    the same state: a hostile signature steered to exactly the cap (it passes the cap and is
//    refused by the root comparison), the valid signature with one bit flipped in its last
//    authentication node (same walk, refused), and the valid signature itself (succeeds). A valid
//    signature at the cap cannot be made without forging, so the accepted action at the cap is
//    composed from these mined parts, and the composition is checked on the two reverts.
// 3. Mined direct verifier calls from about 1,800 steps up to the cap, a fitted gas model, and the
//    per-action worst case at the cap with all-nonzero signature bytes and 357 active chains.
// 4. A signature steered to the cap plus 15 steps (the least total above it) through the same post,
//    mined at the post's state: the verifier refuses it before hashing layer 6.
// Every walk on chain is counted from the trace: one SHA-256 precompile call per FORS leaf (17) and
// per chain step.
import assert from "node:assert/strict";
import { createHash, randomBytes } from "node:crypto";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { Contract, ZeroAddress, getAddress, getBytes, hexlify, keccak256, toQuantity } from "ethers";
import { ROOT, VERIFIER_RUNTIME_HASH, build, dependencyRecord, normalizedRuntime, sourceRecord } from "./build.mjs";
import { ANVIL_SHA256, GAS_PRICE, TX_GAS_LIMIT, Tape, breakdown, createChain, frames, json, pinnedBinary, publicLabelWallet, refuseExisting, revertData, sha256, startNode } from "./lib/local.mjs";
import { PARAMETERS, layerActiveChains, layerSteps, leastSquares, moments, stepDistribution, tail } from "./lib/slh-model.mjs";
import { nativeSearch, reachableLayerSteps, steerSignature } from "./lib/steer.mjs";
import { MAX_CHAIN_STEPS, SIGNATURE_CONTEXT, SUITE, createSigner, verifySignature } from "./sdk/signer.mjs";
import { SUITE_ID, authTuple, authorizeIntent, briefHashOf, grantTuple, intentDigest, postIntent, revokeAllIntent, revokeIntent, withdrawIntent } from "./sdk/intents.mjs";
import { DIGEST_CONTEXT, transcript } from "./reference/transcript.mjs";

const VERSION = "brainchain.local-slh-bound.v3";
const LABEL = "brainchain.pq-slh-account.bound.v2";
const CHAIN_ID = 31337n;
const GENESIS = Date.parse("2026-12-07T12:00:00Z") / 1000;
const UNIT = 1_000_000n;
const EXPIRY = BigInt(GENESIS + 86_400);
const DEADLINE = BigInt(GENESIS + 3_600);
const COMPARISON_LIMIT = 30_000_000n;
const CAP = Number(TX_GAS_LIMIT);
const MAX_ACTIVE = 7 * 51;
const FORS_LEAVES = 17;
const SHA256_PRECOMPILE = "0x0000000000000000000000000000000000000002";
const BAD_SIGNATURE = keccak256(Buffer.from("BadSignature()")).slice(0, 10);
let phase = "inputs";

/** Revert data from a JSON-RPC eth_call error, wherever the provider put it. */
function revertDataOf(error) {
  for (const candidate of [error?.data, error?.info?.error?.data, error?.error?.data, error?.info?.error?.data?.data]) {
    if (typeof candidate === "string" && candidate.startsWith("0x")) return candidate.toLowerCase();
  }
  return null;
}

const seedOf = label => new Uint8Array(createHash("shake256", { outputLength: 72 }).update(label).digest());
/** Deterministic filler bytes, so every run steers the same signature for the same intent. */
const fillerOf = label => n => new Uint8Array(createHash("shake256", { outputLength: n }).update(label).digest());
const round = (value, digits) => Math.round(value * 10 ** digits) / 10 ** digits;
const zeroBytes = hex => getBytes(hex).filter(b => b === 0).length;

async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: "string", default: "/tmp/brainchain-anvil-1.5.1/anvil" },
    out: { type: "string", default: join(ROOT, "reports/bound.json") },
    replay: { type: "string" },
    cache: { type: "string", default: join(ROOT, ".cache/steer") },
    threads: { type: "string", default: "11" },
    "valid-samples": { type: "string", default: "8" },
    // Per-layer steps of the signature steered to the cap: multiples of 15 that add up to it.
    boundary: { type: "string", default: "480,480,480,465,465,465,465" },
    refusal: { type: "string", default: "yes" },
  } });
  assert(["yes", "no"].includes(values.refusal), "--refusal yes|no");
  values.refusal = values.refusal === "yes";
  const validSamples = Number(values["valid-samples"]), threads = Number(values.threads);
  const boundaryTargets = values.boundary.split(",").map(Number);
  assert(Number.isInteger(validSamples) && validSamples >= 2 && validSamples <= 64);
  assert(boundaryTargets.length === 7 && boundaryTargets.every(t => reachableLayerSteps(t)), "boundary layer targets");
  assert(reachableLayerSteps(boundaryTargets[6] + 15), "boundary layer target");
  const boundarySteps = boundaryTargets.reduce((a, b) => a + b, 0);
  const refusalTargets = [...boundaryTargets.slice(0, 6), boundaryTargets[6] + 15];
  const fullRun = boundarySteps === MAX_CHAIN_STEPS;
  const fmt = n => n.toLocaleString("en-US");
  const output = resolve(values.out);
  const tapeOutput = output.replace(/\.json$/, "-transcript.json");
  await refuseExisting(output);
  await refuseExisting(tapeOutput);
  let retained = null, retainedTape = null;
  if (values.replay) {
    retained = JSON.parse(await readFile(values.replay));
    assert.equal(retained.version, VERSION);
    const tapeBytes = await readFile(join(dirname(values.replay), retained.transcript.file));
    assert.equal(sha256(tapeBytes), retained.transcript.sha256, "Retained transcript changed");
    retainedTape = JSON.parse(tapeBytes).items;
    assert.deepEqual(retained.boundary.layerTargets, boundaryTargets);
    assert.equal(retained.validSamples, validSamples);
    assert.equal(Boolean(retained.refusal), values.refusal);
  }
  const sources = await sourceRecord(), dependencies = await dependencyRecord();
  if (retained) {
    assert.deepEqual(sources, retained.provenance.sources);
    assert.deepEqual(dependencies, retained.provenance.installedDependencies);
  }
  const anvil = await pinnedBinary(values.anvil, ANVIL_SHA256);
  const steer = retained ? null : await nativeSearch({ root: ROOT, cacheDir: values.cache, threads, log: entry => console.log(json({ phase, ...entry }).trim()) });

  // 1. Analytic bound with the cap ---------------------------------------------------------------
  phase = "analysis";
  const { layer, total } = stepDistribution();
  const layerMoments = moments(layer), totalMoments = moments(total);
  const analytic = {
    parameters: PARAMETERS,
    hashCounts: {
      note: "Verification of a 32-byte payload under the fixed 37-byte context. Only WOTS+ chain steps vary with the input.",
      hmsg: "two SHA-512 hashes: 143 and 116 input bytes, two compression blocks each",
      seedPrefix: "one cached SHA-512 compression of PK.seed || 104 zero bytes",
      fors: { leafF: 17, nodeH: 17 * 14, rootT: 1, sha512Compressions: 17 * 14 + 4 },
      perLayer: { wotsChains: 51, wotsStepsMin: 45, wotsStepsMax: 750, wotsCompressionT: 10, authenticationH: 9 },
      layers: 7,
      sha256Calls: "17 FORS leaves plus one per WOTS+ chain step (precompile 0x02, 110-byte input)",
    },
    steps: {
      perLayerFormula: "steps = C + (15 - c2) + (15 - c1) + (15 - c0), where C = sum over 48 message digits of (15 - digit) and c2 c1 c0 are the base-16 digits of C",
      perLayerValues: "45 + 15k for k in 0..15, 17..32 and 34..47; no other count occurs",
      uncappedMax: 7 * 750,
      cap: MAX_CHAIN_STEPS,
      capRule: "Before each layer is walked, its steps (read from the lengths word the walk uses) join the running total; if the total exceeds the cap the verifier returns false at once.",
      walkedMax: MAX_CHAIN_STEPS,
      smallestRefusedTotal: MAX_CHAIN_STEPS + 15,
      note: `Every layer walks a multiple of 15 steps, so no signature walks ${fmt(MAX_CHAIN_STEPS + 1)} to ${fmt(MAX_CHAIN_STEPS + 14)} steps; ${fmt(MAX_CHAIN_STEPS + 15)} is the least total the cap refuses.`,
      activeChainsMax: MAX_ACTIVE,
      refusedSignatureWalksAtMost: "the steps of the layers before the one that passes the cap, which is less than the cap",
    },
    distribution: {
      assumption: "Layer messages are hash outputs, modelled as uniform 24-byte strings.",
      perLayerMean: round(layerMoments.mean, 3), perLayerSd: round(layerMoments.sd, 3),
      totalMean: round(totalMoments.mean, 3), totalSd: round(totalMoments.sd, 3),
      probabilityHonestSignatureRefused: tail(total, MAX_CHAIN_STEPS),
      tails: [3000, 3300, 3390, 3500, 4000, 4200, 4500].map(s => ({ stepsAbove: s, probability: tail(total, s) })),
      perLayerProbability: [450, 465, 480, 495, 510, 600, 615].map(t => ({ steps: t, probability: layer[t] })),
    },
    attackerCost: {
      exactBoundary: `layers at exactly ${boundaryTargets.join(", ")} steps: about ${boundaryTargets.reduce((sum, t) => sum + 1 / layer[t], 0).toExponential(2)} hash evaluations`,
      leastRefused: `layers at ${refusalTargets.join(", ")} steps: about ${refusalTargets.reduce((sum, t) => sum + 1 / layer[t], 0).toExponential(2)} hash evaluations`,
      farOver: `4,500 steps needs about ${(1 / tail(layer, 642)).toExponential(1)} evaluations per layer at every layer; such a signature cannot be built, and the verifier would refuse it at the same check`,
    },
  };

  // 2. Node, contracts, deterministic test keys -------------------------------------------------
  phase = "compilation";
  const compiled = await build();
  const artifact = name => compiled.find(c => c.name === name);
  const temp = await mkdtemp(join(tmpdir(), "brainchain-slh-bound-"));
  const tape = new Tape(retainedTape);
  const live = [];
  let node;
  try {
    phase = "local-node";
    node = await startNode(anvil.path, { chainId: CHAIN_ID, genesis: GENESIS, cwd: temp });
    const { provider } = node;
    const chain = await createChain({ provider, chainId: CHAIN_ID, genesis: GENESIS, relayerLabel: `${LABEL}.relayer` });
    const { relayer } = chain;
    const calibration = await chain.send("Cancun calldata calibration", ZeroAddress, "0x" + "ab".repeat(1024), { gasLimit: 100_000n });
    assert.equal(calibration.evidence.gasUsed, 37_384);
    async function deploy(name, args) {
      const a = artifact(name);
      const { receipt } = await chain.send(`deploy ${name}`, null, a.bytecode + a.iface.encodeDeploy(args).slice(2));
      const address = getAddress(receipt.contractAddress);
      assert.equal(normalizedRuntime(await provider.send("eth_getCode", [address, "latest"]), a.immutableReferences), normalizedRuntime(a.runtime, a.immutableReferences));
      return new Contract(address, a.iface, provider);
    }
    // Keys derived from public labels, so every run signs the same intents; they guard nothing.
    async function slhSigner(role) {
      const signer = tape.replaying ? null : createSigner(seedOf(`${LABEL}.${role}`));
      if (signer) live.push(signer);
      const publicKey = await tape.take("publicKey", { role, suite: SUITE }, () => signer.publicKey);
      return {
        role, publicKey, keyHash: keccak256(publicKey),
        async sign(digest) {
          const report = await tape.take("signature", { role, digest }, () => {
            const { signature, chainSteps, attempts } = signer.signReport(digest);
            return { signature, chainSteps, attempts };
          });
          assert(verifySignature(publicKey, digest, report.signature));
          return report;
        },
      };
    }
    const owner = await slhSigner("owner"), session = await slhSigner("session"), worker = await slhSigner("worker");
    const recipient = publicLabelWallet(`${LABEL}.recipient`).address;
    const token = await deploy("RehearsalToken", []);
    const decisions = await deploy("DecisionLog", [relayer, relayer]);
    const models = await deploy("ModelRegistry", [relayer]);
    const board = await deploy("TaskBoard", [token.target, decisions.target, models.target, ZeroAddress, relayer, relayer, [8000, 8000, 8000, 60, 604800, 300, 300, 300, UNIT]]);
    const verifier = await deploy("SlhDsaSha2192sCapped", []);
    assert.equal(keccak256(await provider.getCode(verifier.target)), VERIFIER_RUNTIME_HASH);
    assert.equal(await verifier.MAX_CHAIN_STEPS(), BigInt(MAX_CHAIN_STEPS));
    const account = await deploy("SlhAgentAccount", [verifier.target, board.target, SUITE_ID, owner.keyHash]);
    assert.equal(await account.VERIFIER_RUNTIME_HASH(), VERIFIER_RUNTIME_HASH);
    await chain.send("fund local account", token.target, token.interface.encodeFunctionData("mint", [account.target, 100n * UNIT]));
    const context = { chainId: CHAIN_ID, account: account.target, board: board.target, token: token.target, ownerKeyHash: owner.keyHash };
    const roles = { board: board.target, token: token.target, account: account.target };

    function model(publicKey, signature, digest) {
      const t = transcript(getBytes(publicKey), getBytes(signature), getBytes(digest), DIGEST_CONTEXT);
      const messages = [t.forsRoot, ...t.roots.slice(0, 6)].map(hex => getBytes(hex));
      const perLayer = messages.map(m => layerSteps(m));
      assert.equal(perLayer.reduce((a, b) => a + b, 0), t.chainSteps);
      let running = 0, refusedAtLayer = null;
      for (let i = 0; i < 7 && refusedAtLayer === null; i++) { if (running + perLayer[i] > MAX_CHAIN_STEPS) refusedAtLayer = i; else running += perLayer[i]; }
      return { valid: t.valid && refusedAtLayer === null, rootMatches: t.valid, uncappedSteps: t.chainSteps, walkedSteps: running, refusedAtLayer, perLayer,
        activeChains: messages.slice(0, refusedAtLayer ?? 7).reduce((sum, m) => sum + layerActiveChains(m), 0) };
    }
    function walked(trace, verifierAddress = verifier.target) {
      const frame = frames(trace).find(({ frame }) => frame.to?.toLowerCase() === verifierAddress.toLowerCase())?.frame;
      assert(frame, "verifier not called");
      const calls = frames(frame).filter(({ frame: f }) => f.to?.toLowerCase() === SHA256_PRECOMPILE);
      assert(calls.every(({ frame: f }) => f.type === "STATICCALL" && getBytes(f.input).length === 110));
      return { steps: calls.length - FORS_LEAVES, output: frame.output, gasUsed: Number(BigInt(frame.gasUsed)), error: frame.error ?? null };
    }
    async function steered(label, publicKey, digest, targets, base) {
      const value = await tape.take("steeredSignature", { label, publicKey, digest, targets }, () => {
        const found = steerSignature({ key: Buffer.from(getBytes(publicKey)), payload: Buffer.from(getBytes(digest)), context: DIGEST_CONTEXT,
          targets, random: fillerOf(`${LABEL}.steer.${label}.${digest}`), search: steer.search, base: base ? Buffer.from(getBytes(base)) : undefined });
        return { signature: hexlify(found.signature), perLayer: found.perLayer, searches: found.searches };
      });
      const m = model(publicKey, value.signature, digest);
      assert.deepEqual(m.perLayer, targets);
      return { ...value, model: m };
    }
    async function snapshot() {
      return { ownerNonce: String(await account.ownerNonce()), epoch: String(await account.authorizationEpoch()),
        balance: String(await token.balanceOf(account.target)), tasks: String(await board.count()) };
    }
    async function mineRevert(label, data, expectSteps) {
      const before = await snapshot();
      const { evidence } = await chain.send(label, account.target, data, { expectStatus: 0 });
      const trace = await chain.trace(evidence.transactionHash);
      assert.equal(revertData(trace), BAD_SIGNATURE, `${label}: expected BadSignature`);
      const walk = walked(trace);
      assert.equal(walk.steps, expectSteps, `${label}: walked ${walk.steps}`);
      assert.equal(BigInt(walk.output), 0n);
      assert.deepEqual(await snapshot(), before, `${label}: state changed`);
      const split = breakdown(trace, evidence, { verifier: verifier.target, targets: roles });
      return { gasUsed: evidence.gasUsed, calldata: evidence.calldata, verificationGas: split.verificationGas, verifierForwardedGas: split.verifierForwardedGas,
        walkedSteps: walk.steps, transactionHash: evidence.transactionHash };
    }
    /** Smallest gas limit at which the transaction reaches its BadSignature verdict, by eth_call. */
    async function verdictLimit(data) {
      const verdict = async gas => {
        try { await provider.send("eth_call", [{ from: relayer, to: account.target, data, gas: toQuantity(gas), gasPrice: toQuantity(GAS_PRICE) }, "latest"]); return "success"; }
        catch (error) { return revertDataOf(error) === BAD_SIGNATURE ? "verdict" : "no verdict"; }
      };
      let low = 21_000, high = Number(COMPARISON_LIMIT);
      assert.equal(await verdict(high), "verdict");
      while (high - low > 1) { const mid = Math.floor((low + high) / 2); if (await verdict(mid) === "verdict") high = mid; else low = mid; }
      return high;
    }
    const flipLast = signature => { const b = getBytes(signature).slice(); b[b.length - 1] ^= 1; return hexlify(b); };

    // 3. Each action at the cap -------------------------------------------------------------------
    phase = "boundary";
    const actions = [], hostile = [];
    let refusalPoint = null;
    async function boundary(label, method, args, intent, signer, { keepRefusalPoint = false } = {}) {
      const digest = intentDigest(intent);
      const h = { suite: SUITE_ID, epoch: intent.epoch, nonce: intent.nonce, expiry: intent.expiry };
      const encode = signature => account.interface.encodeFunctionData(method, [...args, authTuple(h, signer.publicKey, signature)]);
      const natural = await signer.sign(digest);
      const naturalModel = model(signer.publicKey, natural.signature, digest);
      assert.equal(naturalModel.walkedSteps, natural.chainSteps);
      const atCap = await steered(`${label} at the cap`, signer.publicKey, digest, boundaryTargets);
      assert.equal(atCap.model.walkedSteps, boundarySteps);
      assert.equal(atCap.model.refusedAtLayer, null);
      const flipped = flipLast(natural.signature);
      assert.equal(model(signer.publicKey, flipped, digest).walkedSteps, natural.chainSteps);

      const capRevert = await mineRevert(`${label}: ${boundarySteps}-step signature`, encode(atCap.signature), boundarySteps);
      const flipRevert = await mineRevert(`${label}: valid signature, last bit flipped`, encode(flipped), natural.chainSteps);
      const capVerdictLimit = await verdictLimit(encode(atCap.signature));
      const flipVerdictLimit = await verdictLimit(encode(flipped));
      if (keepRefusalPoint) refusalPoint = { label, method, args, h, digest, signer, base: atCap.signature, snapshot: await provider.send("evm_snapshot", []),
        nonce: chain.state.nonce, timestamp: chain.state.timestamp, before: await snapshot() };
      const data = encode(natural.signature);
      const minimumGasLimit = Number(BigInt(await provider.send("eth_estimateGas", [{ from: relayer, to: account.target, data, gasPrice: toQuantity(GAS_PRICE) }])));
      const { evidence } = await chain.send(label, account.target, data);
      const trace = await chain.trace(evidence.transactionHash);
      assert(!trace.error);
      const walk = walked(trace);
      assert.equal(walk.steps, natural.chainSteps);
      assert.equal(BigInt(walk.output), 1n);
      const split = breakdown(trace, evidence, { verifier: verifier.target, targets: roles });
      const success = { gasUsed: evidence.gasUsed, minimumGasLimit, calldata: evidence.calldata, verificationGas: split.verificationGas,
        verifierForwardedGas: split.verifierForwardedGas, targetCallGas: split.targetCallGas, accountGas: split.accountGas, walkedSteps: walk.steps,
        transactionHash: evidence.transactionHash };

      // The two reverts differ only in the signature: the gap is the verifier's gas plus calldata.
      const calldataGap = capRevert.calldata.intrinsicGas - flipRevert.calldata.intrinsicGas;
      assert.equal(capRevert.gasUsed - flipRevert.gasUsed, capRevert.verificationGas - flipRevert.verificationGas + calldataGap, `${label}: revert composition`);
      // Bit flip in the last node changes no walk: same verifier gas as the valid signature.
      assert.equal(flipRevert.verificationGas, success.verificationGas, `${label}: flipped and valid signatures cost the same to verify`);
      const verificationDelta = capRevert.verificationGas - success.verificationGas;
      const calldataDelta = capRevert.calldata.intrinsicGas - success.calldata.intrinsicGas;
      const reserveBound = Math.ceil(verificationDelta * 64 / 63) + 2;
      // Check the reserve bound on the reverts, where both limits are measured.
      assert(capVerdictLimit <= flipVerdictLimit + reserveBound + calldataGap, `${label}: reserve bound violated on reverts`);
      const accepted = {
        gasUsed: success.gasUsed + verificationDelta + calldataDelta,
        minimumGasLimitBound: success.minimumGasLimit + reserveBound + calldataDelta,
        how: "success gas plus the verifier and calldata gas the cap signature adds; the limit adds 64/63 of the extra verifier gas (EIP-150 reserve)",
      };
      const row = { label, method, signer: signer.role, digest, naturalSteps: natural.chainSteps, signingAttempts: natural.attempts,
        capSignature: { steps: atCap.model.walkedSteps, perLayer: atCap.perLayer, activeChains: atCap.model.activeChains, zeroBytes: zeroBytes(atCap.signature), searches: atCap.searches },
        capRevert: { ...capRevert, verdictGasLimit: capVerdictLimit }, flipRevert: { ...flipRevert, verdictGasLimit: flipVerdictLimit }, success, accepted };
      actions.push(row);
      hostile.push({ label: `${label}: ${boundarySteps}-step signature`, steps: boundarySteps, outcome: "passes the cap, refused by the root comparison (BadSignature)", gasUsed: capRevert.gasUsed, transactionHash: capRevert.transactionHash });
      hostile.push({ label: `${label}: valid signature, last bit flipped`, steps: natural.chainSteps, outcome: "refused by the root comparison (BadSignature)", gasUsed: flipRevert.gasUsed, transactionHash: flipRevert.transactionHash });
      console.log(json({ phase, label, naturalSteps: natural.chainSteps, capRevert: capRevert.gasUsed, success: success.gasUsed, accepted }).trim());
      return { digest };
    }

    const grant = { suite: SUITE_ID, keyHash: session.keyHash, perPostCap: 10n * UNIT, totalCap: 50n * UNIT, validAfter: BigInt(GENESIS), validUntil: EXPIRY };
    const header = nonce => ({ epoch: 0n, nonce, expiry: EXPIRY });
    const authorized = await boundary("authorize session (root)", "authorize", [grantTuple(grant)], authorizeIntent(context, grant, header(0n)), owner);
    const grantId = authorized.digest;
    const task = { bounty: 5n * UNIT, deadline: DEADLINE, briefHash: briefHashOf("bound request 1"), briefURI: "urn:brainchain:slh-bound:request:1" };
    await boundary("post task (session)", "postTask", [grantId, [task.bounty, task.deadline, task.briefHash, task.briefURI], task.bounty],
      postIntent(context, grantId, session.keyHash, task, task.bounty, header(0n)), session, { keepRefusalPoint: values.refusal });
    await boundary("withdraw (root)", "withdraw", [recipient, 10n * UNIT], withdrawIntent(context, recipient, 10n * UNIT, header(1n)), owner);
    await boundary("revoke session (root)", "revoke", [grantId], revokeIntent(context, grantId, header(2n)), owner);
    await boundary("advance epoch, revokeAll (root)", "revokeAll", [], revokeAllIntent(context, header(3n)), owner);
    assert.equal(await account.authorizationEpoch(), 1n);

    // 4. Direct verifier calls up to the cap, and the gas model ----------------------------------
    phase = "verifier-samples";
    const samples = [];
    async function measure(label, kind, publicKey, signature, digest, extra = {}) {
      const m = model(publicKey, signature, digest);
      const data = verifier.interface.encodeFunctionData("verifyDigest", [publicKey, signature, digest]);
      const { evidence } = await chain.send(label, verifier.target, data, { gasLimit: COMPARISON_LIMIT });
      const trace = await chain.trace(evidence.transactionHash);
      const result = verifier.interface.decodeFunctionResult("verifyDigest", trace.output)[0];
      assert.equal(result, m.valid, `${label}: result`);
      const walk = walked(trace);
      assert.equal(walk.steps, m.walkedSteps, `${label}: walked ${walk.steps}, model ${m.walkedSteps}`);
      samples.push({ label, kind, walkedSteps: m.walkedSteps, uncappedSteps: m.uncappedSteps, perLayer: m.perLayer, refusedAtLayer: m.refusedAtLayer,
        activeChains: m.activeChains, result, gasUsed: evidence.gasUsed, executionGas: evidence.gasUsed - evidence.calldata.intrinsicGas,
        calldata: evidence.calldata, signatureZeroBytes: zeroBytes(signature), transactionHash: evidence.transactionHash, ...extra });
      console.log(json({ phase, sample: label, walkedSteps: m.walkedSteps, gasUsed: evidence.gasUsed, result }).trim());
    }
    const signers = [owner, session, worker];
    for (let i = 0; i < validSamples; i++) {
      const signer = signers[i % signers.length];
      const digest = await tape.take("payload", { index: i }, () => hexlify(randomBytes(32)));
      await measure(`valid sample ${i + 1} (${signer.role} key)`, "valid", signer.publicKey, (await signer.sign(digest)).signature, digest);
    }
    const ladder = [255, 300, 390, 420, 450, 465, 480].filter(t => 7 * t <= boundarySteps);
    for (const t of ladder) {
      const digest = await tape.take("payload", { steered: t }, () => hexlify(fillerOf(`${LABEL}.payload.${t}`)(32)));
      const s = await steered(`sample ${7 * t}`, session.publicKey, digest, Array(7).fill(t));
      await measure(`steered to ${7 * t} steps`, "steered", session.publicKey, s.signature, digest);
    }
    const capTape = actions.map(a => ({ a, signer: { owner, session, worker }[a.signer] }));
    for (const { a, signer } of capTape) {
      const item = tape.items.find(i => i.kind === "steeredSignature" && i.context.label === `${a.label} at the cap`);
      await measure(`${a.label}: ${boundarySteps}-step signature, direct`, "at the cap", signer.publicKey, item.value.signature, a.digest);
    }
    phase = "model";
    const fitted = samples.filter(s => s.refusedAtLayer === null);
    const fit = leastSquares(fitted.map(s => [1, s.walkedSteps, s.activeChains]), fitted.map(s => s.executionGas));
    const [intercept, perStep, perActiveChain] = fit.beta;
    const predict = (steps, active) => intercept + perStep * steps + perActiveChain * active;
    const maxResidual = Math.max(...fit.residuals.map(Math.abs));
    fitted.forEach((s, i) => { s.residual = round(fit.residuals[i], 1); });
    const gasModel = {
      form: "executionGas = intercept + perStep * walkedSteps + perActiveChain * activeChains",
      intercept: round(intercept, 1), perStep: round(perStep, 3), perActiveChain: round(perActiveChain, 3),
      samples: fitted.length, stepRange: [Math.min(...fitted.map(s => s.walkedSteps)), Math.max(...fitted.map(s => s.walkedSteps))],
      residuals: { min: round(Math.min(...fit.residuals), 1), max: round(Math.max(...fit.residuals), 1), maxAbsolute: round(maxResidual, 1) },
    };
    const atCapDirect = samples.filter(s => s.kind === "at the cap");
    const worstVerifierExecution = Math.ceil(Math.max(...atCapDirect.map(s => s.executionGas + perActiveChain * (MAX_ACTIVE - s.activeChains))) + maxResidual);
    const verifierWorstCase = {
      walkedSteps: boundarySteps, activeChains: MAX_ACTIVE, executionGas: worstVerifierExecution,
      measuredAtCap: [Math.min(...atCapDirect.map(s => s.executionGas)), Math.max(...atCapDirect.map(s => s.executionGas))],
      how: "largest mined execution at the cap, plus the active-chain coefficient for each inactive chain, plus the largest model residual",
      modelAtCap: Math.round(predict(boundarySteps, MAX_ACTIVE)),
    };

    // 5. Per-action worst case at the cap ---------------------------------------------------------
    phase = "verdict";
    const perAction = actions.map(a => {
      const direct = atCapDirect.find(s => s.label.startsWith(a.label));
      const extraVerifier = worstVerifierExecution - direct.executionGas;
      const calldataWorst = 12 * a.capSignature.zeroBytes;
      const worstMinimumGasLimit = Math.ceil(a.accepted.minimumGasLimitBound + extraVerifier * 64 / 63 + calldataWorst);
      return {
        action: a.label, naturalSteps: a.naturalSteps, successGasUsed: a.success.gasUsed, successMinimumGasLimit: a.success.minimumGasLimit,
        capRevertGasUsed: a.capRevert.gasUsed, capRevertVerdictGasLimit: a.capRevert.verdictGasLimit,
        acceptedAtCapGasUsed: a.accepted.gasUsed, acceptedAtCapMinimumGasLimit: a.accepted.minimumGasLimitBound,
        worstMinimumGasLimit, margin: CAP - worstMinimumGasLimit, fits: worstMinimumGasLimit <= CAP,
        maxStepsUnder12M: Math.floor(boundarySteps + (CAP - worstMinimumGasLimit) / (perStep * 64 / 63)),
      };
    });
    const binding = perAction.reduce((x, y) => (y.worstMinimumGasLimit > x.worstMinimumGasLimit ? y : x));
    const verdict = { allActionsFit12M: perAction.every(p => p.fits), bindingAction: binding.action, worstMinimumGasLimit: binding.worstMinimumGasLimit,
      margin: binding.margin, largestCapRevert: Math.max(...actions.map(a => a.capRevert.gasUsed)) };
    console.log(json({ phase, verdict }).trim());

    // 6. The least refused total, through the same post at its state ----------------------------
    let refusal = null;
    if (values.refusal) {
      phase = "refusal";
      const p = refusalPoint;
      const over = await steered(`${p.label} just over the cap`, p.signer.publicKey, p.digest, refusalTargets, p.base);
      assert.equal(over.model.refusedAtLayer, 6);
      assert.equal(over.model.uncappedSteps, boundarySteps + 15);
      const differing = getBytes(over.signature).reduce((n, b, i) => n + (b !== getBytes(p.base)[i] ? 1 : 0), 0);
      await measure(`${p.label}: ${boundarySteps + 15}-step signature, direct`, "refused", p.signer.publicKey, over.signature, p.digest);
      const direct = samples.at(-1);
      assert.equal(direct.result, false);
      assert.equal(await provider.send("evm_revert", [p.snapshot]), true);
      chain.state.nonce = p.nonce;
      chain.state.timestamp = p.timestamp;
      assert.deepEqual(await snapshot(), p.before);
      const data = account.interface.encodeFunctionData(p.method, [...p.args, authTuple(p.h, p.signer.publicKey, over.signature)]);
      const mined = await mineRevert(`${p.label}: ${boundarySteps + 15}-step signature`, data, boundarySteps - boundaryTargets[6]);
      const capRow = actions.find(a => a.label === p.label);
      refusal = {
        label: p.label, uncappedSteps: over.model.uncappedSteps, perLayer: over.perLayer, refusedAtLayer: 6, walkedSteps: mined.walkedSteps,
        bytesDifferingFromCapSignature: differing, searches: over.searches,
        throughAccount: { ...mined, savedVersusCapRevert: capRow.capRevert.gasUsed - mined.gasUsed },
        direct: { gasUsed: direct.gasUsed, executionGas: direct.executionGas, result: direct.result, transactionHash: direct.transactionHash },
        note: "Mined after rewinding the node to the snapshot taken before the post succeeded, so the post's nonce is still current.",
      };
      hostile.push({ label: `${p.label}: ${boundarySteps + 15}-step signature`, steps: over.model.uncappedSteps, outcome: `refused by the cap before layer 6 (walked ${mined.walkedSteps})`,
        gasUsed: mined.gasUsed, transactionHash: mined.transactionHash });
      console.log(json({ phase, refusal }).trim());
    }

    // 7. The post's calls against the brief URI's length, through the account ------------------
    // After the rewind the session grant is active with nonce 0 and the board has no task. Each post
    // carries a natural signature; the board's post, the token calls and the account's own gas are read
    // from the trace. The first post is the board's first task; the rest add to the fit.
    let uriSweep = null;
    if (values.refusal) {
      phase = "uri-sweep";
      const lengths = [53, 0, 32, 53, 64, 128, 256, 512, 1024, 4096];
      const rows = [];
      for (const [i, length] of lengths.entries()) {
        const briefURI = "u".repeat(length);
        const t = { bounty: 5n * UNIT, deadline: DEADLINE, briefHash: briefHashOf(`bound uri sweep ${i}`), briefURI };
        const h = header(BigInt(i));
        const digest = intentDigest(postIntent(context, grantId, session.keyHash, t, t.bounty, h));
        const signed = await session.sign(digest);
        const data = account.interface.encodeFunctionData("postTask", [grantId, [t.bounty, t.deadline, t.briefHash, t.briefURI], t.bounty,
          authTuple({ suite: SUITE_ID, ...h }, session.publicKey, signed.signature)]);
        const { evidence } = await chain.send(`post with a ${length}-byte brief URI`, account.target, data);
        const trace = await chain.trace(evidence.transactionHash);
        assert(!trace.error);
        const split = breakdown(trace, evidence, { verifier: verifier.target, targets: roles });
        const call = selector => split.targetCalls.filter(c => c.selector === selector).map(c => c.gasUsed);
        rows.push({ briefURIBytes: length, words: Math.ceil(length / 32), calldataBytes: evidence.calldata.bytes, intrinsicGas: evidence.calldata.intrinsicGas,
          gasUsed: evidence.gasUsed, walkedSteps: signed.chainSteps, verificationGas: split.verificationGas, accountGas: split.accountGas,
          boardPost: call("0xff6a51ce"), approve: call("0x095ea7b3"), balanceOf: call("0x70a08231"), transactionHash: evidence.transactionHash });
        console.log(json({ phase, length, boardPost: rows.at(-1).boardPost, gasUsed: evidence.gasUsed }).trim());
      }
      const later = rows.slice(1);
      const fitBoard = leastSquares(later.map(r => [1, r.words]), later.map(r => r.boardPost[0]));
      uriSweep = {
        note: "Mined after the refusal's rewind: the session grant at nonce 0, the board without tasks. Board and token gas are the callee frames' gas used from the trace.",
        rows,
        boardPostFit: { form: "boardPost = intercept + perWord * ceil(L / 32), over every post but the board's first", intercept: round(fitBoard.beta[0], 1),
          perWord: round(fitBoard.beta[1], 3), maxResidual: round(Math.max(...fitBoard.residuals.map(Math.abs)), 1) },
        firstPostBoardGas: rows[0].boardPost[0],
      };
      console.log(json({ phase, boardPostFit: uriSweep.boardPostFit, firstPostBoardGas: uriSweep.firstPostBoardGas }).trim());
    }

    assert.deepEqual(await sourceRecord(), sources);
    assert.deepEqual(await dependencyRecord(), dependencies);
    const tapeItems = tape.finish();
    const tapeJson = json({ version: `${VERSION}.transcript`, items: tapeItems });
    const report = {
      version: VERSION, recordedAt: new Date().toISOString(), result: "passed", suite: SUITE, signatureContext: SIGNATURE_CONTEXT,
      profile: { chainId: String(CHAIN_ID), hardfork: "Cancun", accountTransactionGasLimit: CAP, verifierComparisonLimit: Number(COMPARISON_LIMIT),
        blockGasLimit: 30_000_000, genesisTimestamp: GENESIS, publicNetwork: false, node: "nonforked loopback Anvil 1.5.1" },
      provenance: { sources, installedDependencies: dependencies, anvilSha256: anvil.sha256, verifierRuntimeHash: VERIFIER_RUNTIME_HASH,
        search: steer?.provenance ?? retained?.provenance.search ?? null, allEnumeratedBytesPreserved: true },
      transcript: { file: basename(tapeOutput), sha256: sha256(tapeJson), items: tapeItems.length },
      keys: { derivation: `createSigner(SHAKE256("${LABEL}.<role>", 72 bytes)); public test keys that guard nothing`, owner: owner.publicKey, session: session.publicKey, worker: worker.publicKey },
      boundary: { layerTargets: boundaryTargets, steps: boundarySteps, fullRun },
      validSamples, refusal: values.refusal ? refusal : null, analytic, actions, samples, model: gasModel, verifierWorstCase, perAction, verdict, hostile, uriSweep,
      relayer: { address: relayer, keyDerivation: `keccak256("${LABEL}.relayer")` },
      limitations: [
        "Local Anvil Cancun execution gas; Nitro data fees are excluded.",
        "A valid signature at the cap needs a forgery, so the accepted action at the cap is composed from mined transactions at the same state; the composition is checked exactly on the two reverts.",
        "The worst case adds the fitted active-chain coefficient and the largest residual to the largest mined execution at the cap; the steps are measured, not extrapolated, but the bound is a measurement, not a proof.",
        "Argument sizes are those of this flow; a longer brief URI costs more calldata and storage.",
      ],
    };
    if (retained) {
      for (const field of ["actions", "samples", "model", "verifierWorstCase", "perAction", "verdict", "hostile", "refusal", "analytic", "uriSweep"]) {
        assert.deepEqual(JSON.parse(json(report[field])), retained[field], `Replay differs in ${field}`);
      }
    }
    await mkdir(dirname(output), { recursive: true });
    await writeFile(tapeOutput, tapeJson, { flag: "wx" });
    await writeFile(output, json(report), { flag: "wx" });
    console.log(json({ result: "passed", model: gasModel, verifierWorstCase, verdict, reportSha256: sha256(json(report)) }).trim());
  } finally {
    for (const item of live) item.destroy?.();
    await node?.stop();
    await rm(temp, { recursive: true, force: true });
  }
}

main().catch(error => { console.error(`[${phase}] ${String(error.stack ?? error.message).replaceAll(ROOT, "$PQ_SLH_ACCOUNT")}`); process.exitCode = 1; });
