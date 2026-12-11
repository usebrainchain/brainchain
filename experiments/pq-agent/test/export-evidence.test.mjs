import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { access, mkdtemp, readFile, readdir, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { id } from "ethers";
import { exportEvidence, publicReport } from "../scripts/export-evidence.mjs";
import { createSigner } from "../sdk/signer.mjs";

const core = JSON.parse(await readFile(new URL("../lib/brainchain/deployments/testnet.json", import.meta.url), "utf8"));

test("standalone export contains exact source hashes and public pins, without automatic reports or repository history", async (t) => {
  const directory = await mkdtemp(join(tmpdir(), "brainchain-evidence-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const output = join(directory, "bundle");
  const result = await exportEvidence({ output });
  assert.equal(result.uploaded, false);
  const manifest = JSON.parse(await readFile(join(output, "BUNDLE.json"), "utf8"));
  assert.equal(manifest.prototypeSource.sha256, result.sourceHash);
  assert.equal(manifest.dependencies.length, 6);
  for (const dep of manifest.dependencies) {
    assert.match(dep.repository, /^https:\/\/github\.com\//);
    assert.match(dep.revision, /^[a-f0-9]{40}$/);
  }
  for (const file of manifest.files) {
    const bytes = await readFile(join(output, file.path));
    assert.equal(createHash("sha256").update(bytes).digest("hex"), file.sha256);
    assert(!file.path.startsWith("reports/"));
    assert(!file.path.split("/").includes(".git"));
    assert(!/\.(pass|keystore\.json)$/.test(file.path));
  }
  for (const original of manifest.prototypeSource.files) {
    assert.equal(manifest.files.find((file) => file.path === original.path)?.sha256, original.sha256);
  }
  await assert.rejects(access(join(output, ".git")), { code: "ENOENT" });
  await assert.rejects(access(join(output, "lib")), { code: "ENOENT" });
  await assert.rejects(access(join(output, "reports")), { code: "ENOENT" });
  const bootstrap = await readFile(join(output, "bootstrap.mjs"), "utf8");
  assert(bootstrap.includes('"--depth=1"'));
  assert(!bootstrap.includes("Co-Authored-By"));
});

test("export never overwrites an existing directory and rejects unpaired receipt inputs", async (t) => {
  const directory = await mkdtemp(join(tmpdir(), "brainchain-evidence-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const sentinel = join(directory, "keep.txt");
  await writeFile(sentinel, "keep");
  await assert.rejects(exportEvidence({ output: directory }), { code: "EEXIST" });
  assert.equal(await readFile(sentinel, "utf8"), "keep");
  await assert.rejects(exportEvidence({ output: join(directory, "bundle"), receipt: sentinel }), /provided together/);
  assert.deepEqual(await readdir(directory), ["keep.txt"]);
});

test("deployment projection excludes journals and private fields while retaining verifiable public identity", () => {
  const signer = createSigner(new Uint8Array(32).fill(81));
  try {
    const contract = (address) => ({ address, runtimeCodeHash: id("runtime"), creationCodeHash: id("creation"), privateKey: "do-not-export", rawTransaction: "do-not-export" });
    const manifest = {
      chainId: "274630", mode: "sent", board: core.contracts.TaskBoard, token: core.contracts.TestUSDG,
      owner: { publicKey: signer.publicKey, publicKeyHash: signer.publicKeyHash, expandedKeyHash: signer.keyHash, seed: "do-not-export" },
      helper: contract("0x0000000000000000000000000000000000000001"),
      verifier: contract("0x0000000000000000000000000000000000000002"),
      account: contract("0x0000000000000000000000000000000000000003"),
      journal: { signedTransaction: "do-not-export" }, password: "do-not-export", relayerPrivateKey: "do-not-export",
    };
    const projected = publicReport("deployment", manifest);
    assert.equal(projected.owner.publicKey, signer.publicKey);
    assert(!JSON.stringify(projected).includes("do-not-export"));
    assert.throws(() => publicReport("deployment", { ...manifest, mode: "dry-run" }));
    assert.throws(() => publicReport("deployment", { ...manifest, chainId: "274663" }));
    assert.throws(() => publicReport("deployment", { ...manifest, board: manifest.account.address }));
    assert.throws(() => publicReport("deployment", { ...manifest, owner: { ...manifest.owner, expandedKeyHash: id("wrong key") } }));
  } finally {
    signer.destroy();
  }
});

test("verification projection excludes free-form metadata and mixed-account evidence cannot be bundled", async (t) => {
  const directory = await mkdtemp(join(tmpdir(), "brainchain-evidence-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const signer = createSigner(new Uint8Array(32).fill(82));
  try {
    const contract = (address) => ({ address, runtimeCodeHash: id("runtime"), creationCodeHash: id("creation") });
    const deployment = {
      chainId: "274630", mode: "sent", board: core.contracts.TaskBoard, token: core.contracts.TestUSDG,
      owner: { publicKey: signer.publicKey, publicKeyHash: signer.publicKeyHash, expandedKeyHash: signer.keyHash },
      helper: contract("0x0000000000000000000000000000000000000001"),
      verifier: contract("0x0000000000000000000000000000000000000002"),
      account: contract("0x0000000000000000000000000000000000000003"),
    };
    const verification = {
      version: "brainchain.pq-deployment-verification.v1", result: "verified", recordedAt: "2026-12-06T00:00:00.000Z",
      context: { chainId: "274630", account: "0x0000000000000000000000000000000000000004", board: core.contracts.TaskBoard, token: core.contracts.TestUSDG },
      ownerKeyHash: signer.keyHash, ownerPublicKeyHash: signer.publicKeyHash, ownerNonce: "3",
      block: { number: "42", timestamp: "1796515200", hash: id("block"), privateData: "do-not-export" },
      codeHashes: Object.fromEntries(["helper", "verifier", "account", "board", "token"].map((name) => [name, id("runtime")])),
      creationCodeHashes: { account: id("creation"), verifier: id("creation") },
      prototypeSource: { version: "brainchain.pq-source.v1", revision: "1".repeat(40), sha256: "2".repeat(64), dirty: false, files: [{ path: "do-not-export" }] },
      limitations: ["do-not-export"], operatorPath: "do-not-export",
    };
    assert(!JSON.stringify(publicReport("verification", verification)).includes("do-not-export"));
    const deploymentPath = join(directory, "deployment.json");
    const verificationPath = join(directory, "verification.json");
    await writeFile(deploymentPath, JSON.stringify(deployment));
    await writeFile(verificationPath, JSON.stringify(verification));
    await assert.rejects(exportEvidence({ output: join(directory, "bundle"), deployment: deploymentPath, verification: verificationPath }), /different accounts/);
    await assert.rejects(access(join(directory, "bundle")), { code: "ENOENT" });
  } finally {
    signer.destroy();
  }
});
