// Same local flow with the existing ML-DSA-65 account (exact bytecode of the 274630 testnet deployment)
// next to the same TaskBoard build, then one per-step table against the retained SLH account report.
import assert from "node:assert/strict";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { Contract, Interface, ZeroAddress, concat, getAddress, getBytes, hexlify, keccak256, toBeHex, toQuantity } from "ethers";
import { ROOT, build, dependencyRecord, normalizedRuntime, sourceRecord } from "./build.mjs";
import { ANVIL_SHA256, GAS_PRICE, Tape, breakdown, createChain, json, pinnedBinary, publicLabelWallet, refuseExisting, revertData, sha256, startNode } from "./lib/local.mjs";
import { briefHashOf } from "./sdk/intents.mjs";

const VERSION = "brainchain.local-pq-account-comparison.v2";
const RELAYER_LABEL = "brainchain.pq-slh-account.compare-relayer.v1";
const CHAIN_ID = 31337n;
const GENESIS = Date.parse("2026-12-07T12:00:00Z") / 1000;
const UNIT = 1_000_000n;
const EXPIRY = BigInt(GENESIS + 86_400);
const DEADLINE = BigInt(GENESIS + 3_600);
const ML_ROOT = fileURLToPath(new URL("../pq-agent/", import.meta.url));
const ML_FILES = ["src/PQAgentAccount.sol", "src/PQVerifier.sol", "sdk/signer.mjs", "sdk/intents.mjs", "out/PQAgentAccount.sol/PQAgentAccount.json",
  "out/PQVerifier.sol/PQVerifier.json", "lib/ethdilithium/test/f1600_170.hex", "lib/ethdilithium/js/mldsa65.js", "reports/deployment.json"];
let phase = "inputs";

async function main() {
  const { values } = parseArgs({ options: {
    anvil: { type: "string", default: "/tmp/brainchain-anvil-1.5.1/anvil" },
    slh: { type: "string", default: join(ROOT, "reports/account.json") },
    out: { type: "string", default: join(ROOT, "reports/comparison.json") },
    replay: { type: "string" },
  } });
  const output = resolve(values.out);
  const tapeOutput = output.replace(/\.json$/, "-transcript.json");
  await refuseExisting(output);
  await refuseExisting(tapeOutput);
  const slhBytes = await readFile(values.slh);
  const slh = JSON.parse(slhBytes);
  assert.equal(slh.version, "brainchain.local-slh-account.v3");
  assert.equal(slh.result, "passed");
  let retained = null, retainedTape = null;
  if (values.replay) {
    retained = JSON.parse(await readFile(values.replay));
    assert.equal(retained.version, VERSION);
    const tapeBytes = await readFile(join(dirname(values.replay), retained.transcript.file));
    assert.equal(sha256(tapeBytes), retained.transcript.sha256);
    retainedTape = JSON.parse(tapeBytes).items;
    assert.equal(retained.slhReport.sha256, sha256(slhBytes));
  }
  const sources = await sourceRecord(), dependencies = await dependencyRecord();
  const mlInputs = await Promise.all(ML_FILES.map(async path => {
    const bytes = await readFile(join(ML_ROOT, path));
    return { path: `ops/pq-agent/${path}`, bytes: bytes.length, sha256: sha256(bytes) };
  }));
  if (retained) {
    assert.deepEqual(sources, retained.provenance.sources);
    assert.deepEqual(dependencies, retained.provenance.installedDependencies);
    assert.deepEqual(mlInputs, retained.provenance.mlInputs);
  }
  const anvil = await pinnedBinary(values.anvil, ANVIL_SHA256);

  // Exact ML-DSA-65 account and verifier bytecode, checked against the public deployment manifest.
  const manifest = JSON.parse(await readFile(join(ML_ROOT, "reports/deployment.json")));
  const mlArtifact = async name => JSON.parse(await readFile(join(ML_ROOT, `out/${name}.sol/${name}.json`)));
  const mlAccount = await mlArtifact("PQAgentAccount"), mlVerifier = await mlArtifact("PQVerifier");
  assert.equal(keccak256(mlAccount.bytecode.object), manifest.creationCodeHashes.account);
  assert.equal(keccak256(mlVerifier.bytecode.object), manifest.creationCodeHashes.verifier);
  const helperRuntime = "0x" + (await readFile(join(ML_ROOT, "lib/ethdilithium/test/f1600_170.hex"), "utf8")).trim();
  assert.equal(keccak256(helperRuntime), manifest.helperRuntimeCodeHash);
  const { createSigner, verifySignature } = await import(join(ML_ROOT, "sdk/signer.mjs"));
  const mlIntents = await import(join(ML_ROOT, "sdk/intents.mjs"));

  phase = "compilation";
  const compiled = await build();
  const artifact = name => compiled.find(c => c.name === name);
  const temp = await mkdtemp(join(tmpdir(), "brainchain-pq-compare-"));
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
    assert.equal(calibration.evidence.gasUsed, 37_384);
    const recipient = publicLabelWallet(`${RELAYER_LABEL}.recipient`).address;
    const deployments = [];
    async function deployRaw(label, data, iface) {
      const { receipt, evidence } = await chain.send(label, null, data);
      const address = getAddress(receipt.contractAddress);
      const runtime = await provider.send("eth_getCode", [address, "latest"]);
      deployments.push({ label, address, gasUsed: evidence.gasUsed, calldata: evidence.calldata, runtimeBytes: getBytes(runtime).length, runtimeCodeHash: keccak256(runtime) });
      return new Contract(address, iface, provider);
    }
    const deploy = (name, args) => deployRaw(`deploy ${name}`, artifact(name).bytecode + artifact(name).iface.encodeDeploy(args).slice(2), artifact(name).iface);
    const token = await deploy("RehearsalToken", []);
    const decisions = await deploy("DecisionLog", [relayer, relayer]);
    const models = await deploy("ModelRegistry", [relayer]);
    const board = await deploy("TaskBoard", [token.target, decisions.target, models.target, ZeroAddress, relayer, relayer, [8000, 8000, 8000, 60, 604800, 300, 300, 300, UNIT]]);
    const boardRuntime = await provider.send("eth_getCode", [board.target, "latest"]);
    assert.equal(keccak256(normalizedRuntime(boardRuntime, artifact("TaskBoard").immutableReferences)), slh.deployments.find(d => d.name === "TaskBoard").normalizedRuntimeCodeHash,
      "TaskBoard differs from the SLH run");

    const signatures = [];
    async function mlSigner(role) {
      const signer = tape.replaying ? null : createSigner();
      if (signer) live.push(signer);
      const publicKey = await tape.take("publicKey", { role, suite: "ML-DSA-65" }, () => signer.publicKey);
      const { expandKey } = await import(join(ML_ROOT, "sdk/signer.mjs"));
      const expandedKey = hexlify(expandKey(publicKey));
      return {
        role, publicKey, expandedKey, keyHash: keccak256(expandedKey),
        async sign(digest) {
          const { signature, signMs } = await tape.take("signature", { role, digest }, () => {
            const start = performance.now();
            const value = signer.sign(digest);
            return { signature: value, signMs: Math.round((performance.now() - start) * 10) / 10 };
          });
          assert(verifySignature(publicKey, digest, signature));
          signatures.push({ role, digest, signMs });
          return signature;
        },
      };
    }
    const owner = await mlSigner("owner"), session = await mlSigner("session");
    const helper = await deployRaw("deploy ML-DSA Keccak helper", concat(["0x61", toBeHex((helperRuntime.length - 2) / 2, 2), "0x8061000b5f395ff3", helperRuntime]), new Interface([]));
    assert.equal(deployments.at(-1).runtimeCodeHash, manifest.helperRuntimeCodeHash);
    const verifierIface = new Interface(mlVerifier.abi), accountIface = new Interface(mlAccount.abi);
    const verifier = await deployRaw("deploy ML-DSA-65 verifier", mlVerifier.bytecode.object + verifierIface.encodeDeploy([helper.target]).slice(2), verifierIface);
    const account = await deployRaw("deploy ML-DSA-65 account", mlAccount.bytecode.object + accountIface.encodeDeploy([verifier.target, board.target, owner.keyHash]).slice(2), accountIface);
    await chain.send("fund local account", token.target, token.interface.encodeFunctionData("mint", [account.target, 100n * UNIT]));
    const context = { chainId: CHAIN_ID, account: account.target, board: board.target, token: token.target };
    const roles = { board: board.target, token: token.target, account: account.target };

    const actions = [], rejections = [];
    async function act(label, method, args, digest, signer) {
      const signature = await signer.sign(digest);
      const data = accountIface.encodeFunctionData(method, [...args, signer.expandedKey, signature]);
      const minimumGasLimit = Number(BigInt(await provider.send("eth_estimateGas", [{ from: relayer, to: account.target, data, gasPrice: toQuantity(GAS_PRICE) }])));
      const { evidence, receipt } = await chain.send(label, account.target, data);
      const split = breakdown(await chain.trace(evidence.transactionHash), evidence, { verifier: verifier.target, targets: roles });
      assert(split.verifierCalled);
      actions.push({ label, method, gasUsed: evidence.gasUsed, minimumGasLimit, calldata: evidence.calldata, ...split, transactionHash: evidence.transactionHash });
      console.log(json({ phase, label, gasUsed: evidence.gasUsed, minimumGasLimit }).trim());
      return { data, receipt, signature };
    }
    async function reject(label, expected, data) {
      const { evidence } = await chain.send(label, account.target, data, { expectStatus: 0 });
      const trace = await chain.trace(evidence.transactionHash);
      const split = breakdown(trace, evidence, { verifier: verifier.target, targets: roles });
      const observed = accountIface.parseError(revertData(trace))?.name ?? "empty revert";
      assert.equal(observed, expected, label);
      rejections.push({ label, expected, observed, classification: split.verifierCalled ? "full verification" : "precheck", gasUsed: evidence.gasUsed,
        executionGas: evidence.gasUsed - evidence.calldata.intrinsicGas, verificationGas: split.verificationGas, calldata: evidence.calldata });
      console.log(json({ phase, rejected: label, observed, gasUsed: evidence.gasUsed }).trim());
    }

    phase = "flow";
    const grant = { keyHash: session.keyHash, perPostCap: 10n * UNIT, totalCap: 25n * UNIT, validAfter: BigInt(GENESIS), validUntil: EXPIRY };
    const grantId = mlIntents.authorizeDigest(context, grant, 0n, EXPIRY);
    assert.equal(await account.authorizeDigest(grant, 0n, EXPIRY), grantId);
    await act("authorize first bounded session (root)", "authorize", [grant, 0n, EXPIRY], grantId, owner);
    const post = (n, bounty, nonce) => ({ id: grantId, bounty, deadline: DEADLINE, briefHash: briefHashOf(`local ML request ${n}`), briefURI: `urn:brainchain:ml-account:request:${n}`, nonce, expiry: EXPIRY });
    const args = p => [p.id, p.bounty, p.deadline, p.briefHash, p.briefURI, p.nonce, p.expiry];
    const p1 = post(1, 10n * UNIT, 0n);
    const first = await act("post first capped task (session, 10 of 25)", "postTask", args(p1), mlIntents.postDigest(context, p1), session);
    const p2 = post(2, 8n * UNIT, 1n);
    const second = await act("post second capped task (session, bounty 8)", "postTask", args(p2), mlIntents.postDigest(context, p2), session);
    phase = "rejections";
    await reject("session: executed first post replayed", "BadNonce", first.data);
    const p3 = post(3, UNIT, 2n);
    const flipped = hexlify(getBytes(second.signature).map((b, i) => (i === 0 ? b ^ 1 : b)));
    await reject("session: bit flip in signature byte 0", "BadSignature", accountIface.encodeFunctionData("postTask", [...args(p3), session.expandedKey, flipped]));
    await reject("session: per-post cap (11 > 10)", "CapExceeded", accountIface.encodeFunctionData("postTask", [...args(post(3, 11n * UNIT, 2n)), session.expandedKey, second.signature]));
    phase = "settlement";
    await act("revoke first session (root)", "revoke", [grantId, 1n, EXPIRY], mlIntents.revokeDigest(context, grantId, 1n, EXPIRY), owner);
    await act("withdraw liquid balance (root, 82)", "withdraw", [recipient, 82n * UNIT, 2n, EXPIRY], mlIntents.withdrawDigest(context, recipient, 82n * UNIT, 2n, EXPIRY), owner);
    await chain.setTime(Number(DEADLINE) + 1);
    const refunds = [];
    for (const taskId of [1n, 2n]) {
      const { evidence } = await chain.send(`finalize unfilled task ${taskId} after its deadline (any sender)`, board.target, board.interface.encodeFunctionData("finalize", [taskId]));
      refunds.push({ taskId: String(taskId), gasUsed: evidence.gasUsed });
    }
    await act("forward deadline refunds (root withdraw, 18)", "withdraw", [recipient, 18n * UNIT, 3n, EXPIRY], mlIntents.withdrawDigest(context, recipient, 18n * UNIT, 3n, EXPIRY), owner);
    assert.equal(await token.balanceOf(recipient), 100n * UNIT);
    assert.equal(await token.balanceOf(account.target), 0n);
    assert.equal(await token.balanceOf(board.target), 0n);

    // Comparison table -----------------------------------------------------------------------
    phase = "comparison";
    const pick = (list, label) => { const found = list.find(x => x.label === label); assert(found, label); return found; };
    const row = (step, s, m) => ({ step,
      slh: s ? { gasUsed: s.gasUsed, minimumGasLimit: s.minimumGasLimit ?? null, calldataBytes: s.calldata.bytes, intrinsicCalldataGas: s.calldata.intrinsicGas,
        verificationGas: s.verificationGas ?? null, targetCallGas: s.targetCallGas ?? null, accountGas: s.accountGas ?? null } : null,
      mlDsa65: m ? { gasUsed: m.gasUsed, minimumGasLimit: m.minimumGasLimit ?? null, calldataBytes: m.calldata.bytes, intrinsicCalldataGas: m.calldata.intrinsicGas,
        verificationGas: m.verificationGas ?? null, targetCallGas: m.targetCallGas ?? null, accountGas: m.accountGas ?? null } : null,
      gasRatio: s && m ? Math.round((s.gasUsed / m.gasUsed) * 100) / 100 : null });
    const sumDeploy = (list, labels) => ({ gasUsed: labels.reduce((a, l) => a + pick(list, l).gasUsed, 0),
      calldata: { bytes: labels.reduce((a, l) => a + pick(list, l).calldata.bytes, 0), intrinsicGas: labels.reduce((a, l) => a + pick(list, l).calldata.intrinsicGas, 0) } });
    const table = [
      row("deploy verifier", sumDeploy(slh.deployments, ["deploy SlhDsaSha2192sCapped"]), sumDeploy(deployments, ["deploy ML-DSA Keccak helper", "deploy ML-DSA-65 verifier"])),
      row("deploy account", sumDeploy(slh.deployments, ["deploy SlhAgentAccount"]), sumDeploy(deployments, ["deploy ML-DSA-65 account"])),
      row("authorize session (root)", pick(slh.actions, "authorize first bounded session (root)"), pick(actions, "authorize first bounded session (root)")),
      row("post first task (session)", pick(slh.actions, "post first capped task (session, 10 of 25)"), pick(actions, "post first capped task (session, 10 of 25)")),
      row("post second task (session)", pick(slh.actions, "post second capped task (session, bounty 8, spend cap 9)"), pick(actions, "post second capped task (session, bounty 8)")),
      row("revoke session (root)", pick(slh.actions, "revoke first session (root)"), pick(actions, "revoke first session (root)")),
      row("advance epoch, revoke all (root)", pick(slh.actions, "advance authorization epoch (root revokeAll)"), null),
      row("withdraw liquid balance (root)", pick(slh.actions, "withdraw liquid balance (root, 72)"), pick(actions, "withdraw liquid balance (root, 82)")),
      row("withdraw deadline refunds (root)", pick(slh.actions, "forward deadline refunds (root withdraw, 28)"), pick(actions, "forward deadline refunds (root withdraw, 18)")),
      row("reject replayed post (precheck)", pick(slh.rejections, "session: executed first post replayed"), pick(rejections, "session: executed first post replayed")),
      row("reject bit-flipped signature (full verification)", pick(slh.rejections, "session: bit flip in randomizer R (byte 0)"), pick(rejections, "session: bit flip in signature byte 0")),
      row("reject over per-post cap (precheck)", pick(slh.rejections, "session: per-post cap (11 > 10)"), pick(rejections, "session: per-post cap (11 > 10)")),
    ];
    const median = values => { const s = [...values].sort((a, b) => a - b); return s.length % 2 ? s[(s.length - 1) / 2] : (s[s.length / 2 - 1] + s[s.length / 2]) / 2; };
    const sizes = {
      slh: { suite: "SLH-DSA-SHA2-192s", publicKeyBytes: 48, keyMaterialInCalldata: 48, signatureBytes: 16224, medianSignMs: slh.summary.medianSlhSignMs },
      mlDsa65: { suite: "ML-DSA-65", publicKeyBytes: 1952, keyMaterialInCalldata: 38112, signatureBytes: 3309, medianSignMs: median(signatures.map(s => s.signMs)) },
    };
    const signedRows = table.filter(r => r.slh && r.mlDsa65 && !r.step.startsWith("deploy") && !r.step.startsWith("reject"));
    const summary = {
      slhMaxSignedActionGas: Math.max(...slh.actions.map(a => a.gasUsed)), mlMaxSignedActionGas: Math.max(...actions.map(a => a.gasUsed)),
      slhToMlGasRatioRange: [Math.min(...signedRows.map(r => r.gasRatio)), Math.max(...signedRows.map(r => r.gasRatio))],
      slhCalldataBytesRange: [Math.min(...signedRows.map(r => r.slh.calldataBytes)), Math.max(...signedRows.map(r => r.slh.calldataBytes))],
      mlCalldataBytesRange: [Math.min(...signedRows.map(r => r.mlDsa65.calldataBytes)), Math.max(...signedRows.map(r => r.mlDsa65.calldataBytes))],
    };
    console.log(json({ phase, summary }).trim());
    assert.deepEqual(await sourceRecord(), sources);
    const tapeItems = tape.finish();
    const tapeJson = json({ version: `${VERSION}.transcript`, items: tapeItems });
    const report = {
      version: VERSION, recordedAt: new Date().toISOString(), result: "passed",
      profile: { chainId: String(CHAIN_ID), hardfork: "Cancun", transactionGasLimit: 12_000_000, publicNetwork: false, node: "nonforked loopback Anvil 1.5.1" },
      provenance: { sources, installedDependencies: dependencies, mlInputs, mlCreationCodeHashes: manifest.creationCodeHashes, mlHelperRuntimeCodeHash: manifest.helperRuntimeCodeHash,
        anvilSha256: anvil.sha256 },
      slhReport: { file: basename(values.slh), sha256: sha256(slhBytes) },
      transcript: { file: basename(tapeOutput), sha256: sha256(tapeJson), items: tapeItems.length },
      sizes, table, summary, ml: { deployments, actions, rejections, refunds, signatures },
      notes: [
        "Both lanes use the same TaskBoard, token and registry builds on separate fresh nodes with the same genesis and fee settings.",
        "The ML-DSA-65 lane uses the account and verifier bytecode deployed on BrainChain testnet 274630 (creation-code hashes checked against its manifest). It has no epoch or revoke-all action and no spend-cap field.",
        "Gas is Cancun execution gas. Nitro data fees scale with calldata and are not included; the ML-DSA lane carries a 38,112-byte expanded key in every call.",
      ],
    };
    if (retained) for (const field of ["table", "ml", "sizes", "summary"]) assert.deepEqual(JSON.parse(json(report[field])), retained[field], field);
    await mkdir(dirname(output), { recursive: true });
    await writeFile(tapeOutput, tapeJson, { flag: "wx" });
    await writeFile(output, json(report), { flag: "wx" });
    console.log(json({ result: "passed", reportSha256: sha256(json(report)) }).trim());
  } finally {
    for (const item of live) item.destroy?.();
    await node?.stop();
    await rm(temp, { recursive: true, force: true });
  }
}

main().catch(error => { console.error(`[${phase}] ${String(error.stack ?? error.message).replaceAll(ROOT, "$PQ_SLH_ACCOUNT").replaceAll(ML_ROOT, "$PQ_AGENT")}`); process.exitCode = 1; });
