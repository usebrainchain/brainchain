#!/usr/bin/env node
// Puts a week's grades to a model that judged none of them, and counts the outcomes its answers would have changed.
// The rule that picks the grades, and what the count can and cannot show, are in docs/weekly-replay.md.
import { createHash } from "node:crypto";
import { readFile, writeFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

import { createPublicClient } from "viem";

import { taskBoardAbi } from "../dist/abi.js";
import { NETWORKS } from "../dist/deployments.js";
import { replayDecision } from "../dist/replay.js";
import { errorMessage, rpcTransport, SERVICES } from "../dist/verify.js";

const DAY = 86_400;
export const SAMPLE = 10;
const RULE = "docs/weekly-replay.md#how-the-grades-are-picked";

class Usage extends Error {}

/** The Unix seconds an ISO week such as 2026-W51 starts and ends at, in UTC. */
export function weekOf(name) {
  const [, year, week] = /^(\d{4})-W(\d{2})$/.exec(name ?? "") ?? [];
  if (!year) throw new Usage("--week is an ISO week, such as 2026-W51");
  const fourth = Date.UTC(Number(year), 0, 4) / 1000;
  const monday = fourth - ((new Date(fourth * 1000).getUTCDay() + 6) % 7) * DAY;
  const from = monday + (Number(week) - 1) * 7 * DAY;
  // An ISO week belongs to the year its Thursday falls in.
  if (new Date((from + 3 * DAY) * 1000).getUTCFullYear() !== Number(year)) throw new Usage(`${year} has no week ${week}`);
  return { from, to: from + 7 * DAY };
}

/** The first block at or after `time`, or undefined while the chain has none. */
export async function firstBlockAt(client, time) {
  const latest = await client.getBlock();
  if (latest.timestamp < BigInt(time)) return undefined;
  let low = 0n;
  let high = latest.number;
  while (low < high) {
    const middle = (low + high) / 2n;
    if ((await client.getBlock({ blockNumber: middle })).timestamp >= BigInt(time)) high = middle;
    else low = middle + 1n;
  }
  return client.getBlock({ blockNumber: low });
}

const ticket = (seed, { set, id }) => createHash("sha256").update(`${seed}:${set}:${id}`).digest("hex");

/** Grades in the order the seed draws them. */
export const drawn = (seed, grades) =>
  grades
    .map((grade) => ({ grade, ticket: ticket(seed, grade) }))
    .sort((a, b) => (a.ticket < b.ticket ? -1 : 1))
    .map(({ grade }) => grade);

/** A model's name without its provider, so deepseek/x and x are the same model. */
const bare = (model) => model.split("/").at(-1).toLowerCase();

const settled = ({ outcome, confidence, paying }) => ({ outcome, confidence, paying });

function rowOf(grade, report) {
  const { recorded, request, runs: [run] } = report;
  const { decision } = run;
  return {
    ...grade,
    task: report.task,
    verdict: report.verdict,
    judge: request.model,
    requestHash: request.requestHash,
    sentHash: request.sentHash,
    recorded: recorded.decision ? settled(recorded.decision) : null,
    status: run.status,
    ms: run.ms,
    ...(run.probabilities ? { probabilities: run.probabilities, paid: run.paid } : {}),
    ...(run.error ? { error: run.error } : {}),
    ...(run.content ? { content: run.content } : {}),
    ...(decision ? { replayed: settled(decision), changed: decision.changed } : {}),
  };
}

/**
 * Walks the drawn grades until `size` of them were put to the model. A grade that cannot be replayed is listed with
 * the reason and the next one takes its place. A call that fails or times out keeps its place.
 */
export async function replaySample({ grades, size, model, replay, log = () => {} }) {
  const sample = [];
  const refused = [];
  for (const grade of grades) {
    if (sample.length === size) break;
    const report = await replay(grade);
    if (report.refused) {
      // An unreachable record is not a refusal: skipping it would draw another sample than the next reader's.
      const unread = report.checks.find((c) => c.status === "error" && c.name === "fetch");
      if (unread) throw new Error(`decision ${grade.id} on set ${grade.set}: ${unread.message}`);
      refused.push({ ...grade, reason: report.refused });
      continue;
    }
    const member = report.recorded.members.find((m) => bare(m.model) === bare(model));
    if (member) throw new Usage(`${model} judged decision ${grade.id} on set ${grade.set} as ${member.role}. Name a model that judged none of the week's grades`);
    sample.push(rowOf(grade, report));
    log(`decision ${grade.id} on set ${grade.set}: ${sample.at(-1).status}${sample.at(-1).changed ? ", outcome changed" : ""}`);
  }
  return { sample, refused };
}

export function summaryOf(grades, { sample, refused }) {
  const count = (status) => sample.filter((row) => row.status === status).length;
  const compared = sample.filter((row) => row.replayed);
  const changed = compared.filter((row) => row.changed);
  return {
    grades: grades.length,
    refused: refused.length,
    sampled: sample.length,
    answered: count("answered"),
    offSchema: count("off-schema"),
    failed: count("failed"),
    timedOut: count("timed out"),
    compared: compared.length,
    changed: changed.length,
    acceptedToRefused: changed.filter((row) => row.recorded.outcome === "the work is accepted").length,
    changedShare: compared.length > 0 ? Number((changed.length / compared.length).toFixed(4)) : null,
  };
}

/** A model that gives the answers a file holds, so its outcomes can be worked out again without asking anyone. */
const answering = (row) => async () => {
  if (!row?.probabilities) throw new Error("the file holds no answer");
  return Response.json({ choices: [{ message: { content: JSON.stringify({ probabilities: row.probabilities }) } }] });
};

/** What differs between a published file and the same week worked out again from the chain and the file's answers. */
export function differences(file, again) {
  const found = [];
  const same = (what, a, b) => JSON.stringify(a) === JSON.stringify(b) || found.push(`${what}: the file says ${JSON.stringify(a)}, and it works out as ${JSON.stringify(b)}`);
  same("seed", file.seed, again.seed);
  same("grades refused", file.refused, again.refused);
  same("grades sampled", file.sample.map((r) => [r.set, r.id]), again.sample.map((r) => [r.set, r.id]));
  if (found.length > 0) return found;
  file.sample.forEach((row, i) => {
    const other = again.sample[i];
    for (const field of ["task", "judge", "requestHash", "sentHash", "recorded", "changed"]) same(`decision ${row.id}, ${field}`, row[field], other[field]);
    same(`decision ${row.id}, replayed outcome`, row.replayed?.outcome, other.replayed?.outcome);
    if ((row.status === "answered") !== Boolean(row.probabilities)) found.push(`decision ${row.id}: ${row.status}, ${row.probabilities ? "with" : "without"} an answer`);
  });
  same("summary", file.summary, summaryOf({ length: again.summary.grades }, file));
  return found;
}

async function gradesOf(client, network, from, to) {
  const [first, end] = await Promise.all([firstBlockAt(client, from), firstBlockAt(client, to)]);
  if (!first || !end) throw new Usage(`${network.name} has no block after the week's end yet, so its grades are not all in`);
  const events = await Promise.all(
    network.sets.map(async (set) => {
      const logs = await client.getContractEvents({ address: set.board, abi: taskBoardAbi, eventName: "WorkGraded", fromBlock: first.number, toBlock: end.number - 1n, strict: true });
      return logs.map((l) => ({ set: set.key, id: Number(l.args.decisionId) }));
    }),
  );
  return events.flat();
}

const HELP = `node scripts/replay-week.mjs --week <2026-W51> --model <id> --base-url <url> --weights <ref> [--out <file>]
node scripts/replay-week.mjs --check <file>

  --week <week>         the ISO week, Monday to Sunday in UTC, once it is over
  --model <id>          a model that judged none of the week's grades
  --base-url <url>      its OpenAI-compatible API, such as http://localhost:11434/v1
  --weights <ref>       which weights that name stands for, such as a revision or
                        digest; written to the file as given
  --api-key-env <NAME>  the environment variable that holds the API key
  --sample <n>          how many grades to put to the model, 1 to 100; ${SAMPLE}
  --timeout <seconds>   for each answer, 1 to 600; 120
  --out <file>          write the result here instead of to stdout
  --check <file>        draw the file's week again and work out its outcomes from
                        the answers it holds, asking no model
  --network <name>      mainnet or testnet; mainnet
  --rpc <url>           another BrainChain RPC
  --parent-rpc <url>    another RPC for Robinhood Chain, which gives the seed

Run npm ci and npm run build first. Exits 0 when at least one answer could be
compared, or the file checks out; 1 when none could, or it does not; 2 on bad
arguments or a chain, record or file that could not be read.`;

const whole = (text, most, flag) => {
  if (!/^[1-9]\d*$/.test(text) || Number(text) > most) throw new Usage(`${flag} is a whole number from 1 to ${most}`);
  return Number(text);
};

function targetOf(values) {
  for (const flag of ["model", "base-url", "weights"]) if (!values[flag]) throw new Usage(`--${flag} is needed`);
  const url = URL.canParse(values["base-url"]) ? new URL(values["base-url"]) : undefined;
  if (!["http:", "https:"].includes(url?.protocol)) throw new Usage("--base-url needs an http or https URL");
  const name = values["api-key-env"];
  const apiKey = name === undefined ? undefined : process.env[name];
  if (name !== undefined && !apiKey) throw new Usage("The variable --api-key-env names is not set");
  if (apiKey && url.protocol === "http:" && !/^(localhost|127(\.\d{1,3}){3}|\[::1\])$/i.test(url.hostname)) throw new Usage("--base-url is plain http, which would send the key unencrypted");
  return { baseUrl: values["base-url"], ...(apiKey ? { apiKey } : {}) };
}

async function main() {
  const text = { type: "string" };
  const names = ["week", "model", "base-url", "weights", "api-key-env", "sample", "timeout", "out", "check", "network", "rpc", "parent-rpc"];
  let values;
  try {
    ({ values } = parseArgs({ options: { ...Object.fromEntries(names.map((n) => [n, text])), help: { type: "boolean" } } }));
  } catch (error) {
    throw new Usage(error.message);
  }
  if (values.help) return console.log(HELP);

  const checking = values.check !== undefined;
  const stray = checking && Object.keys(values).find((n) => !["check", "rpc", "parent-rpc"].includes(n));
  if (stray) throw new Usage(`--${stray} does not go with --check, which reads it from the file`);
  const file = checking ? JSON.parse(await readFile(values.check, "utf8")) : undefined;
  const { week, model, weights } = file ?? values;
  const { from, to } = weekOf(week);
  const size = whole(String(file?.size ?? values.sample ?? SAMPLE), 100, "--sample");
  const timeoutMs = whole(values.timeout ?? "120", 600, "--timeout") * 1000;
  const target = file ? { baseUrl: "http://localhost" } : targetOf(values);
  const networkName = file?.network ?? values.network ?? "mainnet";
  if (!Object.hasOwn(NETWORKS, networkName)) throw new Usage("--network is mainnet or testnet");

  const network = NETWORKS[networkName];
  const client = createPublicClient({ transport: rpcTransport(network.name, values.rpc ?? network.rpc) });
  const { identity } = SERVICES[network.chainId];
  const parent = createPublicClient({ transport: rpcTransport(identity.name, values["parent-rpc"] ?? identity.rpc) });
  const chains = [[client, network.chainId, network.name], [parent, identity.chainId, identity.name]];
  for (const [rpc, id, name] of chains) if ((await rpc.getChainId()) !== id) throw new Usage(`That RPC does not serve ${name}`);

  const seedBlock = await firstBlockAt(parent, to);
  if (!seedBlock) throw new Usage(`${week} is not over yet`);
  const grades = drawn(seedBlock.hash, await gradesOf(client, network, from, to));
  const contexts = new Map(network.sets.map((set) => [set.key, { client, network, set, briefs: new Map(), offline: true }]));
  const held = new Map(file?.sample.map((row) => [`${row.set}:${row.id}`, row]));
  const replay = ({ set, id }) => replayDecision(contexts.get(set), BigInt(id), { ...target, model, timeoutMs, ...(file ? { fetch: answering(held.get(`${set}:${id}`)) } : {}) });
  const drawnSample = await replaySample({ grades, size, model, replay, log: checking ? undefined : (line) => console.error(line) });
  const result = {
    week,
    network: networkName,
    rule: RULE,
    seed: { chainId: identity.chainId, block: Number(seedBlock.number), hash: seedBlock.hash },
    size,
    model,
    weights,
    ...(file ? {} : { ran: new Date().toISOString(), timeoutMs }),
    summary: summaryOf(grades, drawnSample),
    ...drawnSample,
  };

  if (file) {
    const found = differences(file, result);
    console.log(found.length > 0 ? found.join("\n") : `${week}: the seed, the ${file.sample.length} grades drawn, the ${file.refused.length} refused and every outcome work out as the file says.`);
    process.exitCode = found.length > 0 ? 1 : 0;
    return;
  }
  const body = `${JSON.stringify(result, null, 2)}\n`;
  if (values.out) await writeFile(values.out, body);
  else process.stdout.write(body);
  if (result.summary.compared === 0) process.exitCode = 1;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  await main().catch((error) => {
    console.error(error instanceof Usage ? `${error.message}\n\n${HELP}` : errorMessage(error));
    process.exitCode = 2;
  });
}
