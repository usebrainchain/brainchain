// Tests the tests: takes one rule at a time out of a copy of the verifier, runs the test files against that copy, and
// says whether a test failed. The rules are the ones the verdict on a task's grade rests on. Exits 1 when a missing rule
// goes unnoticed, or when BROKEN-CHECKS.md is not this result; --write writes it.
import { spawn } from "node:child_process";
import { cp, mkdir, mkdtemp, readdir, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import ts from "typescript";

const root = fileURLToPath(new URL("..", import.meta.url));

// Each rule, the text in src/verify.ts that holds it, and what stands there once it is gone.
const RULES = [
  ["The record's bytes hash to the payloadHash on chain", "hash === e.payloadHash,", "true,"],
  ["The request to the judges hashes to the inputHash on chain", "input === decision.inputHash,", "true,"],
  ["The Recorded event states the same decision as the log's storage", /e\.kind === decision\.kind &&[^,]*e\.confidenceBps === decision\.confidenceBps,/, "true,"],
  ["The record is of the kind of decision the chain recorded", 'c.check("kind", record.kind === kind,', 'c.check("kind", true,'],
  ["The task the record names is the decision's subject on chain", "task !== undefined && taskSubject(network.chainId, set.board, task) === decision.subject,", "true,"],
  ["The probabilities cover exactly the options asked about", "same(Object.keys(record.probabilities).sort(), [...options].sort()),", "true,"],
  ["The record's answer is the one on chain", "expectedAnswer?.toLowerCase() === decision.answer,", "true,"],
  ["The record's confidence is the one on chain", "Math.round(record.confidence * 10_000) === decision.confidenceBps,", "true,"],
  ["The brief's bytes hash to the briefHash on chain", "if (keccak256(bytes) !== posted.args.briefHash.toLowerCase())", "if (false)"],
  ["The question quotes the task's brief", "state.task?.brief === `${brief.title}\\n\\n${brief.brief}`,", "true,"],
  ["The levels scored against are the brief's", "same(question.criteria, ascending),", "true,"],
  ["The second grader's probability of paying follows from its own probabilities", "Math.abs(second - record.second.paid) < 1e-6 && ", ""],
  ["Jev's probability of paying follows from its own probabilities", " && Math.abs((record.jevPaid ?? jev) - jev) < 1e-6", ""],
  ["The lower of the two graders' probabilities decides", "paying = Math.min(paying, second);", ""],
  ["The confidence follows from the graders' probabilities", "Math.abs(confidence - record.confidence) < 1e-6 && record.answer === (yes ? p.yes : p.no),", "record.answer === (yes ? p.yes : p.no),"],
  ["The answer follows from the graders' probabilities", " && record.answer === (yes ? p.yes : p.no),", ","],
  ["A brief's checks were run", 'if (brief.notOwed === undefined) c.add("checks", "fail",', 'if (brief.notOwed === undefined) c.add("checks", "skip",'],
  ["Work whose checks failed is rejected at 100%", /c\.check\(\s*"checks",\s*decision\.answer === NO && decision\.confidenceBps === 10_000,/, 'c.check("checks", true,'],
  ["Work is accepted only from the task's grade threshold", "decision.answer === YES && bps >= terms.gradeThresholdBps;", "decision.answer === YES;"],
  ["The board did what the grade and threshold call for", "graded.args.accepted === accepts,", "true,"],
];

function without(source, [rule, held, left]) {
  const found = typeof held === "string" ? source.split(held).length - 1 : [...source.matchAll(new RegExp(held, "g"))].length;
  if (found !== 1) throw new Error(`"${rule}": its text is in src/verify.ts ${found} times, not once. Update scripts/broken-checks.mjs`);
  return source.replace(held, () => left);
}

/** Runs the test files in `dir` until one test fails, and gives that test's name after its suite's. */
function firstFailure(dir, files) {
  return new Promise((resolve, reject) => {
    // Its own process group, so stopping it also stops the test files it started.
    const child = spawn(process.execPath, ["--test", "--test-reporter=tap", ...files], { cwd: dir, detached: true, stdio: ["ignore", "pipe", "inherit"], env: { ...process.env, NODE_TEST_CONTEXT: undefined } });
    let out = "";
    let failure;
    let suite;
    child.stdout.setEncoding("utf8").on("data", (chunk) => {
      out += chunk;
      if (failure !== undefined) return;
      const found = /^ *not ok \d+ - (.+)\n/m.exec(out);
      if (!found) return;
      failure = found[1];
      suite = [...out.slice(0, found.index).matchAll(/^# Subtest: (.+)$/gm)].at(-1)?.[1];
      process.kill(-child.pid, "SIGKILL");
    });
    child.on("error", reject);
    child.on("close", (code) => {
      if (failure === undefined && (code !== 0 || !/^# pass [1-9]/m.test(out))) reject(new Error(`the tests in ${dir} did not finish: exit ${code}`));
      else if (files.includes(failure)) reject(new Error(`${failure} did not load in ${dir}, which says nothing about its tests`));
      else resolve(failure && suite && suite !== failure ? `${suite}: ${failure}` : failure);
    });
  });
}

const { version } = JSON.parse(await readFile(join(root, "package.json"), "utf8"));
const source = await readFile(join(root, "src/verify.ts"), "utf8");
const { compilerOptions } = ts.parseConfigFileTextToJson("tsconfig.json", await readFile(join(root, "tsconfig.json"), "utf8")).config;
const compile = (text) => ts.transpileModule(text, { compilerOptions: { ...compilerOptions, module: "ESNext", moduleResolution: "Bundler" }, fileName: "verify.ts" }).outputText;
const files = (await readdir(join(root, "test"))).filter((name) => name.endsWith(".test.mjs")).map((name) => join("test", name));
const copies = RULES.map((rule) => ({ rule: rule[0], text: without(source, rule) }));
const work = await mkdtemp(join(tmpdir(), "broken-checks-"));

async function tested(text, name) {
  const dir = join(work, name);
  await mkdir(dir);
  for (const part of ["package.json", "README.md", "dist", "test"]) await cp(join(root, part), join(dir, part), { recursive: true });
  await symlink(join(root, "node_modules"), join(dir, "node_modules"));
  await writeFile(join(dir, "dist/verify.js"), compile(text));
  return firstFailure(dir, files);
}

try {
  // The whole verifier goes through the same copy too: if a test fails there, no result counts.
  const runs = [{ text: source }, ...copies];
  const waiting = runs.entries();
  const worker = async () => {
    for (const [i, run] of waiting) {
      run.caught = await tested(run.text, String(i));
    }
  };
  await Promise.all(Array.from({ length: Math.max(1, Math.floor(availableParallelism() / 2)) }, worker));
  const [whole, ...broken] = runs;
  if (whole.caught) throw new Error(`the tests fail with every rule in place: ${whole.caught}`);
  for (const { rule, caught } of broken) console.log(`${caught ? "caught" : "MISSED"}  ${rule}${caught ? `: ${caught}` : ""}`);
  const missed = broken.filter(({ caught }) => !caught);
  console.log(`\n${broken.length - missed.length} of ${broken.length} missing rules caught`);
  const page = `# The verifier with a rule missing

A list of passing tests does not show what they would miss. So for each release of \`brainchain-verify\`, one rule at a time is taken out of a copy of it, and its tests run against that copy. A rule is caught when a test then fails.

Version ${version}: ${broken.length - missed.length} of ${broken.length} missing rules caught.

| Rule taken out | Result | First test to fail |
| --- | --- | --- |
${broken.map(({ rule, caught }) => `| ${rule} | ${caught ? "Caught" : "Missed"} | ${caught?.replaceAll("|", "\\|") ?? ""} |`).join("\n")}

These are rules the verdict on a task's grade rests on. The list does not cover every check the tool makes: rulings, receipts, attestations and agent records have tests of their own that are not tried this way yet. A caught rule shows that a test notices when the whole rule is gone, not that every smaller fault in it would be noticed. Rules the tests missed when first tried are named in the [changelog](CHANGELOG.md), with the tests added for them.

To run it: \`npm ci && npm run broken-checks\`. The rules and the text taken out for each are in [scripts/broken-checks.mjs](scripts/broken-checks.mjs).
`;
  const file = join(root, "BROKEN-CHECKS.md");
  if (process.argv.includes("--write")) await writeFile(file, page);
  const stale = (await readFile(file, "utf8").catch(() => "")) !== page;
  if (stale) console.error("BROKEN-CHECKS.md is not this result. Write it with: npm run broken-checks -- --write");
  process.exitCode = missed.length > 0 || stale ? 1 : 0;
} finally {
  await rm(work, { recursive: true, force: true });
}
