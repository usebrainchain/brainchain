import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync } from "node:fs";
import { cp, mkdir, mkdtemp, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { keccak256 } from "ethers";

const root = fileURLToPath(new URL("../", import.meta.url));
const ml = resolve(root, "../pq-agent");
const sha256 = bytes => createHash("sha256").update(bytes).digest("hex");
const manifestSHA = "40a220c7fbc5b0b037f18ee68a8f8a2ede054b377dc16ab1c8e3d7ab2284c028";

async function pinned(path, expected) {
  const bytes = await readFile(path);
  assert.equal(sha256(bytes), expected, `Input differs: ${basename(path)}`);
  return bytes;
}

// The export projects the deployment report and publishes a later verification at block 8319.
// Restore the original block 8309 observation, field order and types. Only the exact original
// manifest can pass the retained comparison's byte-level check.
function originalManifest(deployment, verification, bundle) {
  const { mode, chainId, board, token, owner, helperRuntimeCodeHash, relayer, recordedAt } = deployment;
  const { context, ownerKeyHash, ownerPublicKeyHash, codeHashes, creationCodeHashes } = verification;
  const block = {
    number: deployment.account.blockNumber,
    hash: "0x7766ff5ed22cbea9ea83938db9ff0c17bf9d3ff8e17ef238942b8d6991b78846",
    timestamp: "1796515068",
  };
  assert.equal(block.number, "8309");
  function source(path) {
    const { repository, revision } = bundle.dependencies.find(item => item.path === path);
    return { repository: repository.replace(/\.git$/, ""), revision };
  }
  function contract(name) {
    const { address, transactionHash, gasUsed, runtimeCodeHash, creationCodeHash, blockNumber, initCodeHash } = deployment[name];
    return { name, address, transactionHash, gasUsed, runtimeCodeHash, creationCodeHash, blockNumber: Number(blockNumber), initCodeHash };
  }
  const manifest = {
    mode, chainId, board, token, owner, verifierSource: source("lib/ethdilithium"), coreSource: source("lib/brainchain"),
    prototypeSource: bundle.prototypeSource,
    compiler: { version: "0.8.30+commit.73712a01", evm: "cancun", viaIR: true, optimizerRuns: 1000000 },
    helperRuntimeCodeHash, creationCodeHashes: { verifier: creationCodeHashes.verifier, account: creationCodeHashes.account },
    limitations: ["Unaudited testnet prototype", "Classical parent-chain and TaskBoard authority remain", "Keccak helper core lacks its original source generator"],
    helper: contract("helper"), verifier: contract("verifier"), account: contract("account"), relayer, recordedAt,
    verification: {
      context, ownerKeyHash, ownerPublicKeyHash, ownerNonce: "0", block, blockTag: { blockHash: block.hash, requireCanonical: true },
      codeHashes, creationCodeHashes,
      limitations: [
        "RPC observations at one canonical block, not proof of finality or an independent security audit.",
        "Board and token code are observed, not authenticated against independent source builds; their administration remains outside the PQ account boundary.",
        "Parent-chain security and the opaque Keccak helper provenance remain external assumptions.",
      ],
    },
  };
  const bytes = JSON.stringify(manifest, null, 2) + "\n";
  assert.equal(sha256(bytes), manifestSHA, "Original deployment manifest did not reproduce");
  return bytes;
}

async function main() {
  const { values } = parseArgs({ options: { anvil: { type: "string" }, out: { type: "string" } } });
  assert(values.out?.endsWith(".json"), "Pass --out NEW_FILE.json");
  const output = resolve(values.out);
  const tape = output.slice(0, -5) + "-transcript.json";
  assert(!existsSync(output) && !existsSync(tape), "Choose a fresh output and transcript path");
  const report = join(root, "reports/comparison.json");
  const retained = JSON.parse(await pinned(report, "3cfb761512c8bc36641d3beb311305724a154f7f09be6994df0dce53a1b49e16"));
  const transcript = await pinned(join(root, "reports/comparison-transcript.json"), "b5bb0c4c5f36bd5557524b2623fb13824f38cf1f093a10061980acc58e33a0fe");
  const account = join(root, "reports/account.json");
  await pinned(account, retained.slhReport.sha256);
  const bundle = JSON.parse(await pinned(join(ml, "BUNDLE.json"), "81e2b59cbd729842221f60ab3bab7a14590eadede0094646e9a55b3b8066946b"));
  const deployment = JSON.parse(await pinned(join(ml, "reports/deployment.json"), "966f1d20ab9191847a101bb97b34ec9531fec63bc7131e949b6114bb1fc42c7c"));
  const verification = JSON.parse(await pinned(join(ml, "reports/verification.json"), "ecd15b049c8a707d1dac41ace89ebd9187817b08166b96e74355c5584e3de0d9"));
  for (const row of bundle.files) await pinned(join(ml, row.path), row.sha256);
  await pinned(join(ml, "lib/ethdilithium/js/ntt_mldsa.js"), "ffa44471e1019ef68110cbf0e479c2930df9c13cda3afcef446b632009fdf562");
  await pinned(join(ml, "lib/ethdilithium/js/utils_mldsa.js"), "489c5bc5614efdc8911fca2f447312a353852c82750d8ea2f00d54e46f172cd9");
  for (const row of retained.provenance.mlInputs) {
    const path = row.path.slice("ops/pq-agent/".length);
    if (path === "reports/deployment.json") assert.equal(row.sha256, manifestSHA);
    else await pinned(join(ml, path), row.sha256);
  }
  const manifest = originalManifest(deployment, verification, bundle);
  const { loadVerificationArtifacts, expectedAccountRuntime, expectedVerifierRuntime } = await import("../../pq-agent/sdk/account-verification.mjs");
  const artifacts = await loadVerificationArtifacts();
  const verifierCodeHash = keccak256(expectedVerifierRuntime(artifacts.verifier, deployment.helper.address));
  const accountCodeHash = keccak256(expectedAccountRuntime(artifacts.account, {
    ...verification.context, verifier: deployment.verifier.address, verifierCodeHash, ownerKeyHash: verification.ownerKeyHash,
  }));
  for (const [name, runtime] of [["verifier", verifierCodeHash], ["account", accountCodeHash]]) {
    assert.equal(runtime, deployment[name].runtimeCodeHash);
    assert.equal(runtime, verification.codeHashes[name]);
    assert.equal(keccak256(artifacts[name].bytecode.object), deployment[name].creationCodeHash);
  }

  const temp = await mkdtemp(join(tmpdir(), "brainchain-public-comparison-"));
  try {
    const scratch = join(temp, "pq-slh-account"), agent = join(temp, "pq-agent");
    await mkdir(join(agent, "reports"), { recursive: true });
    await writeFile(join(agent, "reports/deployment.json"), manifest, { flag: "wx" });
    for (const dir of ["src", "sdk", "lib", "out", "node_modules"]) await symlink(join(ml, dir), join(agent, dir), "dir");
    for (const { path, sha256 } of retained.provenance.sources) {
      const source = await pinned(join(root, path), sha256);
      await mkdir(dirname(join(scratch, path)), { recursive: true });
      await writeFile(join(scratch, path), source, { flag: "wx" });
    }
    await cp(join(root, "node_modules"), join(scratch, "node_modules"), { recursive: true, verbatimSymlinks: true });
    const replay = join(temp, "comparison.json");
    const args = [join(scratch, "compare.mjs"), "--replay", report, "--slh", account, "--out", replay];
    if (values.anvil) args.push("--anvil", resolve(values.anvil));
    execFileSync(process.execPath, args, { stdio: ["ignore", "pipe", "inherit"], cwd: scratch });
    const result = JSON.parse(await readFile(replay, "utf8"));
    assert.deepEqual(result, { ...retained, recordedAt: result.recordedAt });
    assert.deepEqual(await readFile(join(temp, "comparison-transcript.json")), transcript);
    result.transcript.file = basename(tape);
    const bytes = JSON.stringify(result, null, 2) + "\n";
    await mkdir(dirname(output), { recursive: true });
    await writeFile(tape, transcript, { flag: "wx" });
    await writeFile(output, bytes, { flag: "wx" });
    console.log(JSON.stringify({ result: "passed", manifestSHA, reportSha256: sha256(bytes), summary: result.summary }, null, 2));
  } finally {
    await rm(temp, { recursive: true, force: true });
  }
}

main().catch(error => { console.error(error.message); process.exitCode = 1; });
