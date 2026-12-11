import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { access, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

const exec = promisify(execFile);
const root = fileURLToPath(new URL("../", import.meta.url));
const deployment = JSON.parse(await readFile(new URL("../lib/brainchain/deployments/testnet.json", import.meta.url), "utf8"));
const manifest = { chainId: "274630", board: deployment.contracts.TaskBoard, token: deployment.contracts.TestUSDG };

test("verification CLI rejects non-testnet targets before any RPC or output", async (t) => {
  const directory = await mkdtemp(join(tmpdir(), "brainchain-pq-verify-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const input = join(directory, "manifest.json");
  const output = join(directory, "result.json");
  for (const change of [{ chainId: "1" }, { board: "0x0000000000000000000000000000000000000001" }, { token: "untrusted-private-value" }]) {
    await writeFile(input, JSON.stringify({ ...manifest, ...change }));
    await assert.rejects(exec(process.execPath, ["scripts/verify-deployment.mjs", input, "--output", output], {
      cwd: root, env: { ...process.env, RPC_URL: "https://rpc.invalid/?token=untrusted-private-value" },
    }), (error) => {
      assert.equal(error.code, 1);
      assert.equal(error.stdout, "");
      assert.equal(error.stderr, "Deployment verification failed during manifest. No verification report was written.\n");
      return true;
    });
  }
  await assert.rejects(access(output), { code: "ENOENT" });
});

test("verification CLI keeps malformed RPC configuration and unsupported flags out of error output", async (t) => {
  const directory = await mkdtemp(join(tmpdir(), "brainchain-pq-verify-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const input = join(directory, "manifest.json");
  await writeFile(input, JSON.stringify(manifest));
  await assert.rejects(exec(process.execPath, ["scripts/verify-deployment.mjs", input], {
    cwd: root, env: { ...process.env, RPC_URL: "https://operator:untrusted-private-value@rpc.invalid" },
  }), (error) => {
    assert.equal(error.code, 1);
    assert.equal(error.stdout, "");
    assert.equal(error.stderr, "Deployment verification failed during RPC configuration. No verification report was written.\n");
    return true;
  });
  await assert.rejects(exec(process.execPath, ["scripts/verify-deployment.mjs", input, "--send=untrusted-private-value"], { cwd: root }), (error) => {
    assert.equal(error.code, 1);
    assert.match(error.stderr, /^Usage: node scripts\/verify-deployment\.mjs MANIFEST/);
    assert(!error.stderr.includes("untrusted-private-value"));
    return true;
  });
});
