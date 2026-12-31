#!/usr/bin/env node
// Fetches the record behind every decision since contract set 3.0.0 and holds each to its hash on chain.
// What the four counts mean, and what they cannot show, is in docs/open-records.md.
import { appendFile, writeFile } from "node:fs/promises";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

import { createPublicClient } from "viem";

import { decisionLogAbi } from "../dist/abi.js";
import { NETWORKS } from "../dist/deployments.js";
import { errorMessage, openRecord, rpcTransport } from "../dist/verify.js";

const RATE = 5;
// Enough for a slow host to answer while the next requests start on time.
const WORKERS = 8;
const PAUSE = 60;
const STATES = ["matched", "withheld", "different", "unopened"];

class Usage extends Error {}

/** Every decision a set's log holds at `block`. An RPC that leaves one out must not shorten the count. */
export async function decisionsAt(client, set, block) {
  const at = { address: set.log, abi: decisionLogAbi };
  const [count, events] = await Promise.all([
    client.readContract({ ...at, functionName: "count", blockNumber: block }),
    client.getContractEvents({ ...at, eventName: "Recorded", fromBlock: BigInt(set.fromBlock), toBlock: block, strict: true }),
  ]);
  const ids = new Set(events.map((e) => e.args.id));
  if (ids.size !== events.length || BigInt(ids.size) !== count) throw new Error(`the log of set ${set.key} counts ${count} decisions, and the RPC returned ${ids.size}`);
  return events;
}

/** Runs `open` over the items, at most `rate` a second. */
async function paced(items, rate, open) {
  const results = new Array(items.length);
  const started = performance.now();
  let next = 0;
  const worker = async () => {
    while (next < items.length) {
      const i = next++;
      const wait = started + (i * 1000) / rate - performance.now();
      if (wait > 0) await sleep(wait);
      results[i] = await open(items[i]);
    }
  };
  await Promise.all(Array.from({ length: WORKERS }, worker));
  return results;
}

/**
 * Opens every decision's record. One that did not open, or did not match, is tried once more after a pause: a host
 * restarts, and a task can be accepted between reading its record and reading the chain. An RPC that fails twice
 * ends the run, since what it leaves unknown belongs to none of the counts.
 */
export async function openAll(decisions, open, { rate = RATE, pauseMs = PAUSE * 1000, log = () => {} } = {}) {
  let done = 0;
  const tried = async (decision) => {
    const result = await open(decision).catch((error) => ({ error }));
    if (++done % 500 === 0) log(`${done} of ${decisions.length} read`);
    return result;
  };
  const results = await paced(decisions, rate, tried);
  const again = results.flatMap(({ state }, i) => (state === "matched" || state === "withheld" ? [] : [i]));
  if (again.length > 0) {
    log(`${again.length} to try again`);
    await sleep(pauseMs);
    const second = await paced(again.map((i) => decisions[i]), rate, open);
    again.forEach((i, n) => (results[i] = second[n]));
  }
  return results;
}

const counted = (rows) => ({ decisions: rows.length, ...Object.fromEntries(STATES.map((state) => [state, rows.filter((r) => r.state === state).length])) });

/** The counts, by set and in all, and each decision whose record did not open or did not match. */
export function reportOf(sets, rows) {
  return {
    total: counted(rows),
    sets: sets.map((set) => ({ set, ...counted(rows.filter((r) => r.set === set)) })),
    problems: rows.filter((r) => r.state === "different" || r.state === "unopened"),
  };
}

/** The report as Markdown, for a terminal or a workflow's summary. */
export function tableOf({ network, block, readAt, total, sets, problems }) {
  const row = (name, c) => `| ${[name, c.decisions, ...STATES.map((state) => c[state])].join(" | ")} |`;
  const cell = (text) => text.replace(/\|/g, "\\|");
  return [
    `Decisions on BrainChain ${network} up to block ${block}, records read ${readAt.slice(0, 16).replace("T", " ")} UTC.`,
    "",
    "| Set | Decisions | Matched | Withheld | Different | Not opened |",
    "| --- | ---: | ---: | ---: | ---: | ---: |",
    ...sets.map((s) => row(s.set, s)),
    ...(sets.length > 1 ? [row("All", total)] : []),
    ...(problems.length > 0 ? ["", "| Set | Decision | Result | Why |", "| --- | ---: | --- | --- |", ...problems.map((p) => `| ${p.set} | ${p.id} | ${p.state === "unopened" ? "not opened" : p.state} | ${cell(p.why)} |`)] : []),
    "",
  ].join("\n");
}

const HELP = `node scripts/open-records.mjs [--set <v3-6>] [--out <file>]

  --set <key>       one contract set; all of them
  --network <name>  mainnet or testnet; mainnet
  --rate <n>        records asked for each second, 1 to 20; ${RATE}
  --pause <n>       seconds before the second try, 0 to 600; ${PAUSE}
  --rpc <url>       another BrainChain RPC
  --out <file>      also write the result here, as JSON
  --summary <file>  also append the table to this file

Run npm ci and npm run build first. Exits 0 when every record opened and
matched or was withheld by rule, 1 when one did not, 2 on bad arguments or a
chain that could not be read.`;

const whole = (value, least, most, flag) => {
  const n = Number(value);
  if (!Number.isInteger(n) || n < least || n > most || value === "") throw new Usage(`${flag} is a whole number from ${least} to ${most}`);
  return n;
};

async function main() {
  let values;
  try {
    const text = { type: "string" };
    ({ values } = parseArgs({ options: { set: text, network: text, rate: text, pause: text, rpc: text, out: text, summary: text, help: { type: "boolean" } } }));
  } catch (error) {
    throw new Usage(error.message);
  }
  if (values.help) return console.log(HELP);

  const name = values.network ?? "mainnet";
  if (!Object.hasOwn(NETWORKS, name)) throw new Usage("--network is mainnet or testnet");
  const network = NETWORKS[name];
  const rate = whole(values.rate ?? RATE, 1, 20, "--rate");
  const pauseMs = whole(values.pause ?? PAUSE, 0, 600, "--pause") * 1000;
  const sets = values.set === undefined ? network.sets : network.sets.filter((s) => s.key === values.set);
  if (sets.length === 0) throw new Usage(`--set is one of ${network.sets.map((s) => s.key).join(", ")}`);

  const client = createPublicClient({ transport: rpcTransport(network.name, values.rpc ?? network.rpc) });
  if ((await client.getChainId()) !== network.chainId) throw new Usage(`That RPC does not serve ${network.name}`);
  const block = await client.getBlockNumber();
  const readAt = new Date().toISOString();
  const decisions = (await Promise.all(sets.map(async (set) => (await decisionsAt(client, set, block)).map((event) => ({ set, event }))))).flat();

  const contexts = new Map(sets.map((set) => [set, { client, network, set, briefs: new Map() }]));
  const opened = await openAll(decisions, ({ set, event }) => openRecord(contexts.get(set), event), { rate, pauseMs, log: (line) => console.error(line) });
  const rows = opened.map((result, i) => ({ set: decisions[i].set.key, id: Number(decisions[i].event.args.id), ...result }));
  const report = { network: name, block: Number(block), readAt, ...reportOf(sets.map((s) => s.key), rows) };

  const table = tableOf(report);
  console.log(table);
  if (values.out) await writeFile(values.out, `${JSON.stringify(report, null, 2)}\n`);
  if (values.summary) await appendFile(values.summary, table);
  if (report.problems.length > 0) process.exitCode = 1;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  await main().catch((error) => {
    console.error(error instanceof Usage ? `${error.message}\n\n${HELP}` : errorMessage(error));
    process.exitCode = 2;
  });
}
