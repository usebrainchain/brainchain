import { execFileSync } from "node:child_process";
import { parseArgs } from "node:util";
import { JsonRpcProvider, getAddress } from "ethers";
import { readKeystore } from "../sdk/keystore.mjs";
import { readPassphrase, readRelayer } from "../sdk/relayer.mjs";
import { verifyAccount } from "../sdk/account-verification.mjs";
import { runExercise } from "../sdk/exercise.mjs";
import { assertSourceUnchanged, sourceRecord } from "../sdk/provenance.mjs";
import { readJson } from "./input.mjs";
import { ROOT, build } from "./deploy.mjs";

async function main() {
  const { values } = parseArgs({ options: {
    send: { type: "boolean", default: false }, deployment: { type: "string" },
    "root-key": { type: "string" }, "session-key": { type: "string" }, "worker-key": { type: "string" }, "password-file": { type: "string" },
    "relayer-keystore": { type: "string" }, "relayer-password-file": { type: "string" }, journal: { type: "string" }, "output-dir": { type: "string" },
  } });
  if (!values.deployment) throw new Error("--deployment is required");
  const manifest = await readJson(values.deployment);
  const prototypeSource = await sourceRecord();
  build();
  execFileSync(process.execPath, ["scripts/check-upstream.mjs"], { cwd: ROOT, stdio: "inherit" });
  await assertSourceUnchanged(prototypeSource);
  const core = await readJson(new URL("../lib/brainchain/deployments/testnet.json", import.meta.url));
  if (String(core.chainId) !== "274630" || String(manifest.chainId) !== "274630"
    || getAddress(manifest.board) !== getAddress(core.contracts.TaskBoard)
    || getAddress(manifest.token) !== getAddress(core.contracts.TestUSDG)) {
    throw new Error("Exercise requires the pinned public BrainChain testnet board and token");
  }
  const provider = new JsonRpcProvider(process.env.RPC_URL || core.rpc, undefined, { cacheTimeout: -1 });
  let password, owner, session, worker;
  try {
    const verification = await verifyAccount(provider, manifest);
    if (!values.send) {
      console.log(JSON.stringify({
        mode: "dry-run", verification,
        plan: { funding: "100000000", perPostCap: "10000000", totalCap: "25000000", successfulPosts: 2, bountyPerPost: "10000000", withdrawal: "80000000", tokenDecimals: 6 },
        keysUnlocked: false, transactionsSent: false,
        next: "Use --send with retained root/session/worker key files, their passphrase file, the relayer files, a journal and a private output directory.",
      }, null, 2));
      return;
    }
    for (const field of ["root-key", "session-key", "worker-key", "password-file", "relayer-keystore", "relayer-password-file", "journal", "output-dir"]) {
      if (!values[field]) throw new Error(`--send requires --${field}`);
    }
    password = await readPassphrase(values["password-file"]);
    owner = await readKeystore(values["root-key"], password);
    session = await readKeystore(values["session-key"], password);
    worker = await readKeystore(values["worker-key"], password);
    const relayer = (await readRelayer(values["relayer-keystore"], values["relayer-password-file"])).connect(provider);
    await runExercise({ provider, manifest, owner, session, worker, relayer, prototypeSource, outputDir: values["output-dir"], journalPath: values.journal, environment: "public BrainChain testnet" });
    console.log("Public-testnet exercise passed. Evidence is saved; no article or social post was published.");
  } finally {
    password?.fill(0); owner?.destroy(); session?.destroy(); worker?.destroy(); provider.destroy();
  }
}

main().catch((error) => {
  const code = typeof error.code === "string" && /^[A-Z_]{1,32}$/.test(error.code) ? error.code : "EXERCISE_FAILED";
  console.error(`Testnet exercise stopped (${code}). Preserve its journal and evidence before investigating; no replacement was attempted.`);
  process.exitCode = 1;
});
