import { execFileSync } from "node:child_process";
import { readFile } from "node:fs/promises";
import { CORE_REVISION, writeReport } from "./deploy.mjs";
import { checkTestnet, PreflightError } from "../sdk/preflight.mjs";

async function main() {
  if (process.argv.length !== 2) throw new PreflightError("INVALID_ARGUMENTS", "Usage: node scripts/preflight.mjs; optionally set RPC_URL");
  const core = new URL("../lib/brainchain/", import.meta.url);
  try {
    const revision = execFileSync("git", ["rev-parse", "HEAD"], { cwd: core, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] }).trim();
    if (revision !== CORE_REVISION) throw new Error("revision");
    execFileSync("git", ["diff", "--quiet", "HEAD", "--", "deployments/testnet.json"], { cwd: core, stdio: "pipe" });
  } catch {
    throw new PreflightError("UNPINNED_MANIFEST", "Core revision or testnet manifest differs from the pinned source");
  }
  const deployment = JSON.parse(await readFile(new URL("../lib/brainchain/deployments/testnet.json", import.meta.url), "utf8"));
  let endpoint;
  try {
    endpoint = new URL(process.env.RPC_URL || deployment.rpc);
    if (!["http:", "https:"].includes(endpoint.protocol) || endpoint.username || endpoint.password || endpoint.hash) throw new Error("endpoint");
  } catch {
    throw new PreflightError("INVALID_RPC_URL", "RPC_URL must be an HTTP(S) URL without user information or a fragment");
  }
  let requestId = 0;
  const provider = {
    async send(method, params) {
      const id = ++requestId;
      const response = await fetch(endpoint, {
        method: "POST", headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id, method, params }), signal: AbortSignal.timeout(10_000),
      });
      if (!response.ok) throw new Error("RPC HTTP failure");
      const payload = await response.json();
      if (payload.jsonrpc !== "2.0" || payload.id !== id || payload.error || !("result" in payload)) throw new Error("RPC response failure");
      return payload.result;
    },
  };
  const report = await checkTestnet(provider, deployment);
  report.coreSource = { repository: "https://github.com/usebrainchain/brainchain", revision: CORE_REVISION };
  await writeReport("testnet-preflight.json", report);
  console.log(`Testnet preflight: ${report.result}. Read-only evidence: reports/testnet-preflight.json`);
  for (const blocker of report.blockers) console.log(blocker);
  for (const warning of report.warnings) console.log(`Warning: ${warning}`);
  console.log("Transaction acceptance remains unproven; this command sends no transactions.");
  if (report.result !== "ready") process.exitCode = 1;
}

main().catch(async (error) => {
  const failure = error instanceof PreflightError ? error : new PreflightError("PREFLIGHT_FAILED", "Preflight could not complete");
  await writeReport("testnet-preflight.json", {
    result: "blocked", recordedAt: new Date().toISOString(),
    scope: "Read-only preflight did not complete; no transaction was sent.",
    error: { code: failure.code, message: failure.message },
  });
  console.error(`${failure.code}: ${failure.message}. Evidence: reports/testnet-preflight.json`);
  process.exitCode = 1;
});
