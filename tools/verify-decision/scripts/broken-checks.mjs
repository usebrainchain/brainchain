// Tests the tests: takes one rule at a time out of a copy of the verifier, runs the test files against that copy, and
// says whether a test failed. The rules are the ones the verdicts on a grade, a ruling and a receipt rest on. Exits 1 when
// a missing rule goes unnoticed, or when BROKEN-CHECKS.md is not this result; --write writes it.
import { spawn } from "node:child_process";
import { cp, mkdir, mkdtemp, readdir, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import ts from "typescript";

const root = fileURLToPath(new URL("..", import.meta.url));

// Each rule, the text in src/verify.ts that holds it, and what stands there once it is gone.
const GRADE = [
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
const RULING = [
  ["The levels the judges were shown are the brief's", "same(state.task?.levels, brief.levels) && ", ""],
  ["The levels shown as paid are the ones the brief pays", " && same(state.task?.paidLevels, brief.levels.slice(0, brief.passIndex + 1)),", ","],
  ["A ruling by Jev alone gives the answer Jev finds most likely", "chosen !== undefined && chosen >= top - 1e-9,", "true,"],
  ["The confidence of a ruling by Jev alone is the probability of its answer", "record.confidence === chosen,", "true,"],
  ["A ruling by several judges follows from the probability each puts on paying", "checkPaying(c, record, { paidOf: (probabilities) => probabilities.pay ?? 0, yes: \"pay\", no: \"refund\" });", ""],
  ["A ruling counts only from the task's ruling threshold", "const confident = bps >= terms.ruleThresholdBps;", "const confident = true;"],
  ["The board applied the ruling, or kept the grade, as the threshold calls for", " ruled.args.confident === confident && (!confident", " (!confident"],
  ["The board paid or refunded as the ruling says", "(!confident || ruled.args.paid === pays)", "true"],
  ["On appeal, the board applied the ruling, or kept the one before it, as the threshold calls for", "appealRuled.args.confident === confident && ", ""],
  ["On appeal, the board paid or refunded as the ruling says", "(!confident || appealRuled.args.paid === pays)", "true"],
];
const PANEL = [
  ["Each judge's probability of paying follows from its own probabilities", "covers && close(judge.paid, paid),", "covers,"],
  ["Each judge's probabilities cover exactly the options asked about", "covers && close(judge.paid, paid),", "close(judge.paid, paid),"],
  ["Jev's probability of paying follows from its own probabilities", "if (jev !== undefined && !close(record.jevPaid, jev))", "if (false)"],
  ["A panel never decides on one judge alone", "if (members.length < 2) {", "if (members.length < 1) {"],
  ["The value of each way to combine the judges follows from their probabilities", "} else if (!close(value, given)) wrong.push(", "} else if (false) wrong.push("],
  ["The record gives a value for every way it could have combined them", "if (!Object.hasOwn(rules, name)) wrong.push(", "if (false) wrong.push("],
  ["A panel short of a judge pays only from the higher bar", "const yes = paying >= (bar ?? 0.5);", "const yes = paying >= 0.5;"],
  ["The higher bar is the one BrainChain sets", "if (degraded && degraded.bar !== DEGRADED_BAR)", "if (false)"],
];
const RECEIPT = [
  ["The receipt is signed by the key that recorded the decision", "else if (!eq(signer, sender)) c.add(", "else if (false) c.add("],
  ["The receipt names the key that signed it", "else if (brain && !eq(brain, signer)) c.add(", "else if (false) c.add("],
  ["The receipt is of a version BrainChain signs", "if (p.version !== 1 && p.version !== 2) wrong.push(", "if (false) wrong.push("],
  ["Only a receipt that signs its subject may state one", "(p.version === 2 ? BYTES32.test(String(p.subject)) : p.subject === undefined) &&", ""],
  ["The receipt names the decision's subject", 'if (p.version === 2 && !eq(p.subject ?? "", d.decision.subject)) wrong.push(', "if (false) wrong.push("],
  ["The receipt names the decision's chain", "if (p.chainId !== network.chainId) wrong.push(", "if (false) wrong.push("],
  ["The receipt names the log that holds the decision", "if (!eq(p.decisionLog, set.log)) wrong.push(", "if (false) wrong.push("],
  ["The receipt names the decision", "if (p.decision !== d.id.toString()) wrong.push(", "if (false) wrong.push("],
  ["The receipt carries the decision's evidence hash", "else if (!eq(p.evidence, evidence)) wrong.push(", "else if (false) wrong.push("],
  ["A receipt's evidence hash needs one on the record to match", "if (!evidence) wrong.push(", "if (!evidence) void ("],
  ["A receipt for a task's decision is for a task", 'if (p.job !== "task") return c.add(', "if (false) return c.add("],
  ["The decision is the one the board settled the task on", "if (last !== d.id) {", "if (false) {"],
  ["The outcome for a task is what the board did", "p.outcome === settled,", "true,"],
  ["A decision that settles no paid job has no receipt", 'if (d.outside?.rule !== "x402-grade") return c.add(', "if (false) return c.add("],
  ["A receipt for a paid grade is for a grade", 'if (p.job !== "grade") return c.add(', "if (false) return c.add("],
  ["A paid grade is accepted only from the board's grade bar", "answer === YES && confidenceBps >= bar;", "answer === YES;"],
  ["The outcome for a paid grade is what its answer and the bar give", "p.outcome === expected,", "true,"],
];
const PAID = [
  ["The receipt and the record state the same payment", "fields.filter((f) => named[f] !== claimed[f]);", "[];"],
  ["A record that hides who paid is opened only by the payer's wallet, transaction and salt", "payments.find((p) => eq(p.commitment, commitment));", "payments[0];"],
  ["On such a record, the receipt states the payment's network, asset and amount", "COMMITTED_FIELDS.filter((f) => fields.includes(f) && committed[f] !== claimed[f]);", "[];"],
  ["A payment that did not go through fails", 'if (!moved) return c.add("receipt-payment", "fail",', 'if (!moved) return c.add("receipt-payment", "skip",'],
  ["The payer sent the amount", "sent === amount && to !== undefined,", "to !== undefined,"],
  ["BrainChain received the amount", "sent === amount && to !== undefined,", "sent === amount,"],
  ["Only transfers of the asset named count, on Base and Robinhood Chain", "if (!eq(address, asset)) continue;", ""],
  ["Only the asset named counts, on Solana", "if (of !== mint || ", "if ("],
  ["The list of wallets BrainChain takes payment on is signed by its key on chain", "if (!eq(signer, brain)) {", "if (false) {"],
  ["That list is for the decision's chain", "if (manifest?.chainId !== network.chainId || !valid)", "if (!valid)"],
];
const JUDGED = [
  ["The receipt is the one the record names", "if (receipt.receipt_id !== kept.id) wrong.push(", "if (false) wrong.push("],
  ["The receipt is for the judge's model", "if (receipt.model !== judge.model) wrong.push(", "if (false) wrong.push("],
  ["The receipt is for a chat completion", 'if (receipt.method !== "POST" || receipt.endpoint !== "/v1/chat/completions") wrong.push(', "if (false) wrong.push("],
  ["The gateway received the request the record names", "if (received !== judge.requestHash) wrong.push(", "if (false) wrong.push("],
  ["That request is the question and state the record publishes", "if (state !== undefined && !rebuilt) wrong.push(", "if (false) wrong.push("],
  ["The gateway verified the enclave that answered", /if \(upstream\?\.result !== "verified" \|\| .*?\) wrong\.push\((?="it records no TEE)/, "if (false) wrong.push("],
  ["The answer was served before the decision was recorded", "if (BigInt(receipt.served_at) > recordedAt + SERVED_SLACK) wrong.push(", "if (false) wrong.push("],
  ["The session record the receipt cites holds", "if (sessionWrong.length > 0) wrong.push(", "if (false) wrong.push("],
  ["The receipt is signed by a key the gateway attests", "if (key && signedBy(receipt, key)) {", "if (key) {"],
  ["A receipt under an earlier key is signed by that key", "if (!found || !signedBy(receipt, found)) return", "if (!found) return"],
  ["A kept report of an earlier key that does not hold fails", '"unattested" in kept) return { status: "fail",', '"unattested" in kept) return { status: "skip",'],
  ["A receipt fails with the release or key custody behind its signature", 'if (held?.status === "fail") wrong.push(', "if (false) wrong.push("],
];
const GROUPS = [
  ["A task's grade", GRADE],
  ["A ruling on a dispute or an appeal", RULING],
  ["A panel of judges, on a grade or a ruling", PANEL],
  ["The receipt for a paid job", RECEIPT],
  ["The payment a receipt states", PAID],
  ["The receipt for a judge's answer", JUDGED],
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
const MAIN = join("test", "verify.test.mjs");
const copies = GROUPS.flatMap(([group, rules]) => rules.map((rule) => ({ group, rule: rule[0], text: without(source, rule) })));
const work = await mkdtemp(join(tmpdir(), "broken-checks-"));

const table = (group, runs) => `## ${group}

| Rule taken out | Result | First test to fail |
| --- | --- | --- |
${runs.map(({ rule, caught }) => `| ${rule} | ${caught ? "Caught" : "Missed"} | ${caught?.replaceAll("|", "\\|") ?? ""} |`).join("\n")}`;

async function tested(text, name) {
  const dir = join(work, name);
  await mkdir(dir);
  for (const part of ["package.json", "README.md", "dist", "test"]) await cp(join(root, part), join(dir, part), { recursive: true });
  await symlink(join(root, "node_modules"), join(dir, "node_modules"));
  await writeFile(join(dir, "dist/verify.js"), compile(text));
  // verify.test.mjs holds nearly every test of these rules, so the other files start only when it passes.
  return (await firstFailure(dir, [MAIN])) ?? firstFailure(dir, files.filter((file) => file !== MAIN));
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
  for (const { group, rule, caught } of broken) console.log(`${caught ? "caught" : "MISSED"}  ${group}: ${rule}${caught ? `: ${caught}` : ""}`);
  const missed = broken.filter(({ caught }) => !caught);
  console.log(`\n${broken.length - missed.length} of ${broken.length} missing rules caught`);
  const page = `# The verifier with a rule missing

A list of passing tests does not show what they would miss. So for each release of \`brainchain-verify\`, one rule at a time is taken out of a copy of it, and its tests run against that copy. A rule is caught when a test then fails.

Version ${version}: ${broken.length - missed.length} of ${broken.length} missing rules caught.

${GROUPS.map(([group]) => table(group, broken.filter((run) => run.group === group))).join("\n\n")}

These are rules the verdicts on a task's grade, a ruling and a receipt rest on. Most of the first table holds for a ruling too. The list does not cover every check the tool makes: how it reads the attestation and session records behind a judge's receipt, and its checks of agent records, have tests of their own that are not tried this way yet. A caught rule shows that a test notices when the whole rule is gone, not that every smaller fault in it would be noticed. Rules the tests missed when first tried are named in the [changelog](CHANGELOG.md), with the tests added for them.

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
