import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { lstat, mkdir, readFile, readdir, realpath, rm, writeFile } from "node:fs/promises";
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { getAddress, isHexString, keccak256 } from "ethers";
import { assertSourceUnchanged, sourceRecord } from "../sdk/provenance.mjs";
import { expandKey, KEY_BYTES } from "../sdk/signer.mjs";
import { verifyReceipt } from "../sdk/receipts.mjs";
import { readJson } from "./input.mjs";

const root = fileURLToPath(new URL("../", import.meta.url));
const pins = [
  ["lib/ethdilithium", "https://github.com/ZKNoxHQ/ETHDILITHIUM.git", "ccdc874beed00253e5ed7818c0c4d40fb3989ccc"],
  ["lib/ethdilithium/lib/InterfaceVerifier", "https://github.com/ZKNOXHQ/InterfaceVerifier.git", "5ec0596c7fad2fcdde8bdb2dd50565858c84007c"],
  ["lib/ethdilithium/lib/sstore2", "https://github.com/0xsequence/sstore2.git", "0a28fe61b6e81de9a05b462a24b9f4ba8c70d5b7"],
  ["lib/forge-std", "https://github.com/foundry-rs/forge-std.git", "f3dae6e6ee381f25eb6a246f7da9b85c91a68219"],
  ["lib/openzeppelin-contracts", "https://github.com/OpenZeppelin/openzeppelin-contracts.git", "dbb6104ce834628e473d2173bbc9d47f81a9eec3"],
  ["lib/brainchain", "https://github.com/usebrainchain/brainchain.git", "9a056ff7e27f1a416cb7634b5e0da244d6c1e87a"],
];
const txNames = new Set(["faucet", "fund-account", "authorize", "post-first", "post-second", "revoke", "withdraw"]);
const checkNames = new Set(["altered-root-grant", "classical-root-signature", "per-post-cap", "altered-brief-hash", "altered-brief-uri", "classical-session-signature", "post-replay", "cumulative-cap", "valid-before-revocation", "revoked-session"]);
const errorNames = new Set([null, "BadSignature", "CapExceeded", "BadNonce", "GrantRevoked"]);
const core = JSON.parse(await readFile(new URL("../lib/brainchain/deployments/testnet.json", import.meta.url), "utf8"));

function hash(value) { assert(isHexString(value, 32)); return value.toLowerCase(); }
function uint(value) { assert(typeof value === "string" && /^(0|[1-9][0-9]*)$/.test(value) && BigInt(value) < 1n << 256n); return value; }
function time(value) { assert(typeof value === "string" && /^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d{3})?Z$/.test(value) && Number.isFinite(Date.parse(value))); return value; }
function bool(value) { assert(typeof value === "boolean"); return value; }
function list(value) { assert(Array.isArray(value) && value.length <= 512); return value; }
function keys(value, names, convert) { return Object.fromEntries(names.map((name) => [name, convert(value[name])])); }
function optional(value, names, convert) { return Object.fromEntries(names.filter((name) => value[name] !== undefined).map((name) => [name, convert(value[name])])); }
function context(value) {
  assert.equal(String(value.chainId), "274630");
  const result = { chainId: "274630", ...keys(value, ["account", "board", "token"], getAddress) };
  assert.equal(result.board, getAddress(core.contracts.TaskBoard));
  assert.equal(result.token, getAddress(core.contracts.TestUSDG));
  return result;
}
function source(value) {
  assert.equal(value.version, "brainchain.pq-source.v1");
  assert(/^[a-f0-9]{40}$/.test(value.revision) && /^[a-f0-9]{64}$/.test(value.sha256));
  return { version: value.version, revision: value.revision, sha256: value.sha256, dirty: bool(value.dirty) };
}
function transaction(value) {
  return {
    ...optional(value, ["address"], getAddress),
    ...optional(value, ["transactionHash", "runtimeCodeHash", "creationCodeHash", "initCodeHash"], hash),
    ...optional(value, ["gasUsed"], uint),
    ...optional(value, ["blockNumber"], (v) => uint(typeof v === "number" && Number.isSafeInteger(v) ? String(v) : v)),
  };
}

export function publicReport(kind, value) {
  assert(value && typeof value === "object" && !Array.isArray(value));
  if (kind === "deployment") {
    assert.equal(value.mode, "sent");
    const identity = context({ ...value, account: value.account?.address });
    assert(isHexString(value.owner?.publicKey, KEY_BYTES));
    const owner = { publicKey: value.owner.publicKey, publicKeyHash: hash(value.owner.publicKeyHash), expandedKeyHash: hash(value.owner.expandedKeyHash) };
    assert.equal(owner.publicKeyHash, keccak256(owner.publicKey));
    assert.equal(owner.expandedKeyHash, keccak256(expandKey(owner.publicKey)));
    const result = {
      mode: "sent", chainId: identity.chainId, board: identity.board, token: identity.token,
      owner, helper: transaction(value.helper), verifier: transaction(value.verifier), account: transaction(value.account),
      ...optional(value, ["recordedAt"], time), ...optional(value, ["relayer"], getAddress),
      ...optional(value, ["boardRuntimeCodeHash", "tokenRuntimeCodeHash", "helperRuntimeCodeHash"], hash),
    };
    for (const name of ["helper", "verifier", "account"]) assert(result[name].address && result[name].runtimeCodeHash);
    for (const name of ["verifier", "account"]) assert(result[name].creationCodeHash);
    if (value.prototypeSource) result.prototypeSource = source(value.prototypeSource);
    return result;
  }
  if (kind === "verification") {
    assert.equal(value.version, "brainchain.pq-deployment-verification.v1");
    assert.equal(value.result, "verified");
    return {
      version: value.version, result: "verified", recordedAt: time(value.recordedAt), context: context(value.context),
      ...keys(value, ["ownerKeyHash", "ownerPublicKeyHash"], hash), ownerNonce: uint(value.ownerNonce),
      block: { ...keys(value.block, ["number", "timestamp"], uint), hash: hash(value.block.hash) },
      codeHashes: keys(value.codeHashes, ["helper", "verifier", "account", "board", "token"], hash),
      creationCodeHashes: keys(value.creationCodeHashes, ["account", "verifier"], hash), prototypeSource: source(value.prototypeSource),
    };
  }
  assert.equal(kind, "exercise");
  assert.equal(value.version, "brainchain.pq-testnet-exercise.v1");
  assert.equal(value.result, "passed");
  assert.equal(value.environment, "public BrainChain testnet");
  assert.equal(String(value.chainId), "274630");
  return {
    version: value.version, result: "passed", environment: value.environment, chainId: "274630", recordedAt: time(value.recordedAt),
    prototypeSource: source(value.prototypeSource), context: context(value.context),
    codeHashes: keys(value.codeHashes, ["helper", "verifier", "account", "board", "token"], hash),
    run: {
      ...keys(value.run, ["id", "delegationId", "ownerPublicKeyHash", "sessionPublicKeyHash", "workerPublicKeyHash"], hash),
      ...keys(value.run, ["startedAt", "deadline", "expiry", "funding", "perPostCap", "totalCap"], uint), recipient: getAddress(value.run.recipient),
    },
    transactions: list(value.transactions).map((tx) => { assert(txNames.has(tx.name)); return { name: tx.name, ...transaction(tx) }; }),
    tasks: list(value.tasks).map((task) => ({ ...keys(task, ["taskId", "bounty", "deadline"], uint), ...keys(task, ["transactionHash", "briefHash"], hash), poster: getAddress(task.poster) })),
    checks: list(value.checks).map((check) => {
      assert(checkNames.has(check.name) && ["accepted", "rejected", "passed"].includes(check.result));
      assert(errorNames.has(check.expectedError) && errorNames.has(check.observedError));
      return { name: check.name, result: check.result, expectedError: check.expectedError, observedError: check.observedError, callDataHash: hash(check.callDataHash) };
    }),
    receipt: keys(value.receipt, ["verifiedInFreshProcess", "differentTaskRejected", "wrongWorkerRejected"], bool),
    final: {
      ...keys(value.final, ["ownerNonce", "spent", "sessionNonce", "accountBalance", "withdrawn", "postedBounties"], uint), revoked: bool(value.final.revoked),
      taskStatuses: list(value.final.taskStatuses).map((task) => keys(task, ["taskId", "status"], uint)),
    },
  };
}

function bootstrap() {
  return `import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { mkdir } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
const root = fileURLToPath(new URL("./", import.meta.url));
const manifest = JSON.parse(readFileSync(join(root, "BUNDLE.json"), "utf8"));
const pins = ${JSON.stringify(pins, null, 2)};
const gitEnv = Object.fromEntries(Object.entries(process.env).filter(([key]) => !key.startsWith("GIT_")));
Object.assign(gitEnv, { GIT_AUTHOR_NAME: "Mizuki", GIT_AUTHOR_EMAIL: "kamiyo-ai@users.noreply.github.com", GIT_COMMITTER_NAME: "Mizuki", GIT_COMMITTER_EMAIL: "kamiyo-ai@users.noreply.github.com" });
function git(cwd, args) { return execFileSync("git", args, { cwd, env: gitEnv, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] }).trim(); }
try {
  for (const file of manifest.files) {
    assert(!file.path.startsWith("/") && !file.path.split("/").includes(".."));
    assert.equal(createHash("sha256").update(readFileSync(join(root, file.path))).digest("hex"), file.sha256, "Bundle file differs: " + file.path);
  }
  if (!existsSync(join(root, ".git"))) {
    git(root, ["init", "--initial-branch=main"]);
    git(root, ["add", "--", "."]);
    git(root, ["-c", "user.name=Mizuki", "-c", "user.email=kamiyo-ai@users.noreply.github.com", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "commit", "-m", "record pq account source snapshot"]);
  }
  for (const [path, url, revision] of pins) {
    const target = join(root, path);
    await mkdir(dirname(target), { recursive: true });
    if (!existsSync(join(target, ".git"))) {
      await mkdir(target, { recursive: true });
      git(target, ["init"]);
      git(target, ["fetch", "--depth=1", url, revision]);
      git(target, ["checkout", "--detach", "FETCH_HEAD"]);
    }
    assert.equal(git(target, ["rev-parse", "HEAD"]), revision, "Dependency revision differs: " + path);
    git(target, ["diff", "--quiet", "HEAD", "--"]);
  }
  console.log("Public dependencies checked. Run npm ci, node scripts/check-upstream.mjs, npm test and npm run rehearse.");
} catch {
  console.error("Bootstrap failed. Check bundle hashes, Git availability, public repository access and dependency revisions.");
  process.exitCode = 1;
}
`;
}

async function testFiles(path = "test") {
  const stat = await lstat(join(root, path));
  assert(stat.isDirectory() && !stat.isSymbolicLink(), "Test directories must not be symlinks");
  const files = [];
  for (const entry of await readdir(join(root, path), { withFileTypes: true })) {
    assert(!entry.isSymbolicLink(), "Test source must not contain symlinks");
    const child = `${path}/${entry.name}`;
    if (entry.isDirectory()) files.push(...await testFiles(child));
    else if (/\.(sol|mjs)$/.test(entry.name)) files.push(child);
  }
  return files;
}

export async function exportEvidence(options) {
  assert(typeof options.output === "string" && options.output.length > 0, "An explicit new output directory is required");
  assert.equal(Boolean(options.receipt), Boolean(options["receipt-context"]), "Receipt and trusted context must be provided together");
  const output = resolve(options.output);
  const parent = await realpath(dirname(output));
  const relativeParent = relative(await realpath(root), parent);
  assert(relativeParent.startsWith(`..${sep}`) || relativeParent === ".." || isAbsolute(relativeParent), "Export outside the prototype directory");
  const snapshot = await sourceRecord();
  const files = new Map();
  const reports = {};
  const paths = [...snapshot.files.map((file) => file.path), ...await testFiles(), "README.md", "OPERATOR.md"];
  for (const path of paths) {
    const stat = await lstat(join(root, path));
    assert(stat.isFile() && !stat.isSymbolicLink(), "Only regular source files may be exported");
    files.set(path, await readFile(join(root, path)));
  }
  for (const kind of ["deployment", "verification", "exercise"]) {
    if (!options[kind]) continue;
    reports[kind] = publicReport(kind, await readJson(options[kind]));
    files.set(`reports/${kind}.json`, Buffer.from(JSON.stringify(reports[kind], null, 2) + "\n"));
  }
  let boundContext;
  let boundCode;
  let boundOwner;
  for (const [kind, report] of Object.entries(reports)) {
    const identity = kind === "deployment" ? context({ ...report, account: report.account.address }) : report.context;
    const code = kind === "deployment" ? Object.fromEntries(["helper", "verifier", "account"].map((name) => [name, report[name].runtimeCodeHash])) : keys(report.codeHashes, ["helper", "verifier", "account"], hash);
    const owner = kind === "deployment" ? report.owner.publicKeyHash : kind === "verification" ? report.ownerPublicKeyHash : report.run.ownerPublicKeyHash;
    if (boundContext) {
      assert.deepEqual(identity, boundContext, "Public reports refer to different accounts");
      assert.deepEqual(code, boundCode, "Public reports refer to different runtimes");
      assert.equal(owner, boundOwner, "Public reports refer to different root identities");
    }
    boundContext = identity;
    boundCode = code;
    boundOwner = owner;
  }
  if (options.receipt) {
    const envelope = await readJson(options.receipt);
    const expected = await readJson(options["receipt-context"]);
    const trusted = { ...keys(expected, ["chainId", "taskId"], uint), ...keys(expected, ["account", "board"], getAddress), ...keys(expected, ["delegationId", "requestHash", "resultHash", "signerKeyHash"], hash) };
    assert.equal(trusted.chainId, "274630");
    assert.equal(trusted.board, getAddress(core.contracts.TaskBoard));
    if (boundContext) assert.deepEqual(keys(trusted, ["chainId", "account", "board"], (value) => value), keys(boundContext, ["chainId", "account", "board"], (value) => value), "Receipt belongs to a different account");
    if (reports.exercise) {
      assert.equal(trusted.delegationId, reports.exercise.run.delegationId);
      assert.equal(trusted.signerKeyHash, reports.exercise.run.workerPublicKeyHash);
      assert(reports.exercise.tasks.some((task) => task.taskId === trusted.taskId && task.briefHash === trusted.requestHash), "Receipt does not match an exercised task");
    }
    assert(verifyReceipt(envelope, trusted), "Receipt did not verify against the supplied trusted context");
    const uri = new URL(envelope.receipt.resultURI);
    assert(["urn:", "ipfs:", "https:"].includes(uri.protocol) && !uri.username && !uri.password && !uri.search && !uri.hash, "Receipt URI contains private or unsupported location data");
    files.set("reports/work-receipt.json", Buffer.from(JSON.stringify(envelope, null, 2) + "\n"));
    files.set("reports/receipt-context.json", Buffer.from(JSON.stringify(trusted, null, 2) + "\n"));
  }
  files.set("bootstrap.mjs", Buffer.from(bootstrap()));
  files.set(".gitignore", Buffer.from("lib/\nnode_modules/\nout/\ncache/\nbroadcast/\nartifacts/\nreports/\n.env\n.env.*\n*.pass\n*.keystore.json\n"));
  files.set("REPRODUCE.md", Buffer.from(`# Reproduce the PQ agent experiment

Requires Node.js 24+, Git and Foundry with Solidity 0.8.30. This directory contains a source snapshot and explicitly selected public reports. It includes no operator keys, transaction journals or private repository history.

Run from this directory:

\`\`\`sh
node bootstrap.mjs
npm ci
node scripts/check-upstream.mjs
npm test
npm run rehearse
\`\`\`

Bootstrap checks bundle file hashes, records a neutral local source snapshot, and fetches only the public dependency commits listed in BUNDLE.json. Network access is required for public Git and npm dependencies. Rehearsal starts its own local Anvil chain; it does not submit public transactions.

When reports/deployment.json is included, independently verify its deployed code:

\`\`\`sh
node scripts/verify-deployment.mjs reports/deployment.json --output reports/verified-again.json
\`\`\`

When a receipt and its context are included:

\`\`\`sh
node scripts/verify-receipt.mjs reports/work-receipt.json reports/receipt-context.json
\`\`\`

Check the worker identity and task context against your own trusted records. Receipt verification alone does not establish work correctness or payment. Exercise summaries contain transaction hashes and check results; separate negative-call calldata files are excluded. Export validates and projects report fields, but does not independently prove their assertions. The verification command checks live code against the local build.

BUNDLE.json records the original source revision and content digest. The bootstrap commit has a new local revision; it does not recreate private history. The source content digest is the reproducible comparison. README.md and OPERATOR.md retain links to the broader operations repository where applicable.
`));
  await assertSourceUnchanged(snapshot);
  const manifest = {
    version: "brainchain.pq-evidence-bundle.v1", prototypeSource: snapshot,
    dependencies: pins.map(([path, repository, revision]) => ({ path, repository, revision })),
    files: [...files].sort(([a], [b]) => a.localeCompare(b)).map(([path, data]) => ({ path, sha256: createHash("sha256").update(data).digest("hex"), bytes: data.length })),
  };
  await mkdir(output, { mode: 0o700 });
  try {
    for (const [path, data] of files) {
      await mkdir(join(output, dirname(path)), { recursive: true });
      await writeFile(join(output, path), data, { mode: 0o600, flag: "wx" });
    }
    await writeFile(join(output, "BUNDLE.json"), JSON.stringify(manifest, null, 2) + "\n", { mode: 0o600, flag: "wx" });
  } catch (error) {
    await rm(output, { recursive: true, force: true });
    throw error;
  }
  return { exported: true, files: files.size + 1, sourceHash: snapshot.sha256, uploaded: false };
}

async function main() {
  const { values } = parseArgs({ options: Object.fromEntries(["output", "deployment", "verification", "exercise", "receipt", "receipt-context"].map((name) => [name, { type: "string" }])) });
  console.log(JSON.stringify(await exportEvidence(values)));
}

if (process.argv[1] && process.argv[1] !== "-" && await realpath(process.argv[1]) === await realpath(fileURLToPath(import.meta.url))) {
  main().catch(() => { console.error("Evidence export failed. Use a new directory outside the prototype and valid explicit public report inputs; no upload was attempted."); process.exitCode = 1; });
}
