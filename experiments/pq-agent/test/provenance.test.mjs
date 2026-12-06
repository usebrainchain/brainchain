import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtemp, mkdir, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { assertSourceUnchanged, sourceRecord } from "../sdk/provenance.mjs";

async function fixture(t) {
  const root = await mkdtemp(join(tmpdir(), "pq-provenance-"));
  t.after(() => rm(root, { recursive: true, force: true }));
  for (const directory of ["src", "sdk", "scripts"]) await mkdir(join(root, directory));
  for (const [path, content] of Object.entries({
    "src/Account.sol": "contract Account {}\n",
    "sdk/signer.mjs": "export const suite = 'ML-DSA-65';\n",
    "scripts/deploy.mjs": "export const chainId = 274630;\n",
    "foundry.toml": "[profile.default]\n",
    "package.json": '{"name":"test"}\n',
    "package-lock.json": '{"lockfileVersion":3}\n',
  })) await writeFile(join(root, path), content);
  const git = (...args) => execFileSync("git", args, { cwd: root, stdio: "pipe" });
  git("init", "-q");
  git("add", ".");
  git("-c", "user.name=Mizuki", "-c", "user.email=kamiyo-ai@users.noreply.github.com", "commit", "-qm", "add fixture");
  return { root, git };
}

test("source evidence identifies exact files without local paths or contents", async (t) => {
  const { root, git } = await fixture(t);
  const record = await sourceRecord(root);
  assert.equal(record.revision, git("rev-parse", "HEAD").toString().trim());
  assert.equal(record.dirty, false);
  assert.equal(record.files.length, 6);
  assert.match(record.sha256, /^[0-9a-f]{64}$/);
  assert(!JSON.stringify(record).includes(root));
  assert(!JSON.stringify(record).includes("contract Account"));
  await assertSourceUnchanged(record, root);
});

test("modified, untracked and removed source changes invalidate a prepared plan", async (t) => {
  const { root } = await fixture(t);
  const original = await sourceRecord(root);
  const path = join(root, "src/Account.sol");
  const contents = await readFile(path);
  await writeFile(path, "contract Changed {}\n");
  const modified = await sourceRecord(root);
  assert.equal(modified.dirty, true);
  assert.notEqual(modified.sha256, original.sha256);
  await assert.rejects(assertSourceUnchanged(original, root), /source changed/);
  await writeFile(path, contents);
  await writeFile(join(root, "sdk/untracked.mjs"), "export const changed = true;\n");
  const untracked = await sourceRecord(root);
  assert.equal(untracked.dirty, true);
  assert(untracked.files.some((file) => file.path === "sdk/untracked.mjs"));
  await assert.rejects(assertSourceUnchanged(original, root), /source changed/);
  await rm(join(root, "sdk/untracked.mjs"));
  await rm(path);
  const removed = await sourceRecord(root);
  assert.equal(removed.dirty, true);
  assert(!removed.files.some((file) => file.path === "src/Account.sol"));
  await assert.rejects(assertSourceUnchanged(original, root), /source changed/);
});

test("reports, dependency artifacts, tests and secret files are excluded", async (t) => {
  const { root } = await fixture(t);
  const original = await sourceRecord(root);
  for (const path of ["reports/deployment.json", "lib/dependency.sol", "test/private.test.mjs", "sdk/.env", "sdk/root.key", "sdk/root.json", "sdk/artifacts/generated.json"]) {
    await mkdir(join(root, path, ".."), { recursive: true });
    await writeFile(join(root, path), "excluded fixture\n");
  }
  assert.deepEqual(await sourceRecord(root), original);
});

test("source symlinks cannot silently pull in files outside the prototype", async (t) => {
  const { root } = await fixture(t);
  await symlink("../package.json", join(root, "sdk/linked.mjs"));
  await assert.rejects(sourceRecord(root), /must not be symlinks/);
});

test("source evidence works inside a repository subdirectory", async (t) => {
  const { root, git } = await fixture(t);
  const nested = join(root, "ops/pq-agent");
  await mkdir(nested, { recursive: true });
  for (const path of ["src/Account.sol", "sdk/signer.mjs", "scripts/deploy.mjs", "foundry.toml", "package.json", "package-lock.json"]) {
    await mkdir(join(nested, path, ".."), { recursive: true });
    await writeFile(join(nested, path), await readFile(join(root, path)));
  }
  git("add", "ops");
  git("-c", "user.name=Mizuki", "-c", "user.email=kamiyo-ai@users.noreply.github.com", "commit", "-qm", "add nested fixture");
  assert.equal((await sourceRecord(nested)).dirty, false);
  await writeFile(join(nested, "sdk/signer.mjs"), "export const changed = true;\n");
  assert.equal((await sourceRecord(nested)).dirty, true);
});
