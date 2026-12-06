import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { getAddress } from "ethers";
import { loadVerificationArtifacts, verifyAccount } from "../sdk/account-verification.mjs";
import { assertSourceUnchanged, sourceRecord } from "../sdk/provenance.mjs";
import { readJson, writeJson } from "./input.mjs";

const root = fileURLToPath(new URL("../", import.meta.url));
const usage = "Usage: node scripts/verify-deployment.mjs MANIFEST [--output FILE]; optionally set RPC_URL";
const readMethods = new Set(["eth_chainId", "eth_getBlockByNumber", "eth_getCode", "eth_call"]);
let phase = "arguments";

async function main() {
  const { values, positionals } = parseArgs({
    options: { output: { type: "string" }, help: { type: "boolean", default: false } }, allowPositionals: true,
  });
  if (values.help) {
    assert.equal(positionals.length, 0);
    assert.equal(values.output, undefined);
    console.log(usage);
    return;
  }
  assert.equal(positionals.length, 1);
  if (values.output !== undefined) assert(values.output.length > 0);

  phase = "manifest";
  const manifest = await readJson(positionals[0]);
  const deployment = await readJson(new URL("../lib/brainchain/deployments/testnet.json", import.meta.url));
  assert.equal(String(deployment.chainId), "274630");
  assert.equal(String(manifest?.chainId), "274630");
  assert.equal(getAddress(manifest.board), getAddress(deployment.contracts.TaskBoard));
  assert.equal(getAddress(manifest.token), getAddress(deployment.contracts.TestUSDG));

  phase = "RPC configuration";
  const endpoint = new URL(process.env.RPC_URL || deployment.rpc);
  assert(["http:", "https:"].includes(endpoint.protocol) && !endpoint.username && !endpoint.password && !endpoint.hash);

  phase = "local source";
  const prototypeSource = await sourceRecord();
  phase = "dependency checks and build";
  execFileSync(process.execPath, ["scripts/check-upstream.mjs"], { cwd: root, stdio: "pipe", maxBuffer: 4 * 1024 * 1024 });
  execFileSync("forge", ["build"], { cwd: root, stdio: "pipe", maxBuffer: 4 * 1024 * 1024 });
  phase = "local artifacts";
  const artifacts = await loadVerificationArtifacts();
  await assertSourceUnchanged(prototypeSource);

  let requestId = 0;
  const provider = {
    async send(method, params) {
      assert(readMethods.has(method));
      const id = ++requestId;
      const response = await fetch(endpoint, {
        method: "POST", headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id, method, params }), signal: AbortSignal.timeout(10_000),
      });
      assert(response.ok);
      const payload = await response.json();
      assert(payload.jsonrpc === "2.0" && payload.id === id && !payload.error && Object.hasOwn(payload, "result"));
      return payload.result;
    },
  };
  phase = "onchain verification";
  const verified = await verifyAccount(provider, manifest, artifacts);
  phase = "source consistency";
  await assertSourceUnchanged(prototypeSource);
  const report = {
    version: "brainchain.pq-deployment-verification.v1",
    result: "verified",
    recordedAt: new Date().toISOString(),
    scope: "Independent read-only verification against the local build and pinned testnet board/token; no transaction sent.",
    prototypeSource,
    ...verified,
  };
  if (values.output !== undefined) {
    phase = "output";
    await writeJson(values.output, report);
  }
  console.log(JSON.stringify(report, null, 2));
}

main().catch((error) => {
  if (phase === "arguments") console.error(usage);
  else if (phase === "output" && error?.code === "EEXIST") console.error("Output already exists; choose a new file. Nothing was overwritten.");
  else if (phase === "output") console.error("Could not write a complete verification report.");
  else console.error(`Deployment verification failed during ${phase}. No verification report was written.`);
  process.exitCode = 1;
});
