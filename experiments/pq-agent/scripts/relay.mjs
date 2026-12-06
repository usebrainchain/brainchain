import { execFileSync } from "node:child_process";
import assert from "node:assert/strict";
import { parseArgs } from "node:util";
import { JsonRpcProvider, getAddress, keccak256, toUtf8Bytes } from "ethers";
import { withDeploymentJournal } from "../sdk/deployment-journal.mjs";
import { inspectRelay, prepareRelay, TESTNET_LIMITS } from "../sdk/relay.mjs";
import { readRelayer } from "../sdk/relayer.mjs";
import { assertSourceUnchanged, sourceRecord } from "../sdk/provenance.mjs";
import { readJson, writeJson } from "./input.mjs";
import { ROOT, build } from "./deploy.mjs";

async function main() {
  const { values } = parseArgs({ options: {
    envelope: { type: "string" }, context: { type: "string" }, deployment: { type: "string" }, output: { type: "string" },
    relayer: { type: "string" }, journal: { type: "string" }, send: { type: "boolean", default: false },
    "relayer-keystore": { type: "string" }, "relayer-password-file": { type: "string" },
  } });
  for (const field of ["envelope", "context", "deployment", "output", "relayer"]) if (!values[field]) throw new Error(`Missing --${field}`);
  if (!values.send && (values["relayer-keystore"] || values["relayer-password-file"])) throw new Error("Dry runs accept only the public relayer address");
  const envelope = await readJson(values.envelope), trusted = await readJson(values.context), manifest = await readJson(values.deployment);
  const source = await sourceRecord();
  build();
  execFileSync(process.execPath, ["scripts/check-upstream.mjs"], { cwd: ROOT, stdio: "inherit" });
  const deployment = await readJson(new URL("../lib/brainchain/deployments/testnet.json", import.meta.url));
  if (getAddress(manifest.board) !== getAddress(deployment.contracts.TaskBoard) || getAddress(manifest.token) !== getAddress(deployment.contracts.TestUSDG)) {
    throw new Error("Deployment differs from the pinned public testnet board and token");
  }
  const provider = new JsonRpcProvider(process.env.RPC_URL || deployment.rpc, undefined, { cacheTimeout: -1 });
  try {
    if (!values.send) {
      const plan = await prepareRelay(provider, envelope, trusted, manifest, values.relayer);
      await assertSourceUnchanged(source);
      await writeJson(values.output, { ...plan, prototypeSource: source });
      console.log("Relay prepared and simulated. No wallet was unlocked and no transaction was sent.");
      return;
    }
    for (const field of ["journal", "relayer-keystore", "relayer-password-file"]) if (!values[field]) throw new Error(`--send requires --${field}`);
    const inspected = await inspectRelay(provider, envelope, trusted, manifest);
    const wallet = (await readRelayer(values["relayer-keystore"], values["relayer-password-file"])).connect(provider);
    if (wallet.address !== getAddress(values.relayer)) throw new Error("Relayer keystore differs from the selected public address");
    const identity = {
      chainId: "274630", relayer: wallet.address, ownerKeyHash: trusted.ownerKeyHash, board: trusted.board, token: trusted.token,
      sourceHash: source.sha256, sourceRevision: source.revision,
      profileHash: keccak256(toUtf8Bytes(JSON.stringify({ account: trusted.account, codeHashes: inspected.verified.codeHashes, limits: TESTNET_LIMITS }))),
    };
    const name = envelope.request.action + "-" + envelope.digest.slice(2);
    const result = await withDeploymentJournal(values.journal, identity, async (journal) => {
      if (!journal.hasStage(name)) await prepareRelay(provider, envelope, trusted, manifest, wallet.address);
      await assertSourceUnchanged(source);
      return journal.submit({
        name, signer: wallet, to: inspected.transaction.to, data: inspected.transaction.data,
        expectedRuntimeHash: inspected.verified.codeHashes.account, limits: TESTNET_LIMITS,
        beforeBroadcast: () => prepareRelay(provider, envelope, trusted, manifest, wallet.address),
      });
    });
    const evidence = JSON.parse(JSON.stringify({ mode: "sent", digest: envelope.digest, action: envelope.request.action, prototypeSource: source, ...result }));
    try { await writeJson(values.output, evidence); }
    catch (error) {
      if (error.code !== "EEXIST") throw error;
      assert.deepEqual(await readJson(values.output), evidence, "Existing relay evidence differs; it was not overwritten");
    }
    console.log(`Intent mined: ${result.transactionHash}. Evidence written.`);
  } finally {
    provider.destroy();
  }
}

main().catch((error) => { console.error(error.message); process.exitCode = 1; });
