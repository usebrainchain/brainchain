#!/usr/bin/env node
// Who validates BrainChain, and what each validator has done, read from the
// rollup contract on Robinhood Chain.
//
//   node tools/validators.mjs                        mainnet, the last 30 days
//   node tools/validators.mjs --network testnet      testnet
//   node tools/validators.mjs --days 7               a shorter window
//   node tools/validators.mjs --validator 0x…        fail unless this address may validate and acted on every day with assertions
//   node tools/validators.mjs --node http://localhost:10000
//                                                    compare every assertion with a BrainChain node of your own
//   node tools/validators.mjs --rpc https://…        another Robinhood Chain RPC
//
// Exit 0: nothing wrong. 1: a finding, printed as FAIL. 2: something could not be read.
//
// No dependencies: plain fetch and JSON-RPC, one request at a time, with retries.

import { readFile } from "node:fs/promises";
import { pathToFileURL } from "node:url";

const PARENTS = {
  mainnet: { name: "Robinhood Chain", chainId: 4663, rpc: "https://rpc.mainnet.chain.robinhood.com", deployedAt: 97_087_315 },
  testnet: { name: "Robinhood Chain testnet", chainId: 46630, rpc: "https://rpc.testnet.chain.robinhood.com", deployedAt: 141_887_218 },
};

const CREATED = "0x901c3aee23cf4478825462caaab375c606ab83516060388344f0650340753630";
const CONFIRMED = "0xfc42829b29c259a7370ab56c8f69fce23b5f351a9ce151da453281993ec0090c";

const CALLS = {
  getValidators: "0xb7ab4db5",
  validatorWhitelistDisabled: "0x12ab3d3b",
  paused: "0x5c975abb",
  isStaked: "0x6177fd18",
  amountStaked: "0xef40a670",
};

const LOG_PAGE = 10_000_000;
// The public RPC answers 429 to batches of 50 in a row.
const BATCH = 25;
const DAY = 86_400;

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
const hex = (n) => `0x${n.toString(16)}`;
const day = (time) => new Date(time * 1000).toISOString().slice(0, 10);
const addressAt = (data, word) => `0x${data.slice(2 + 64 * word + 24, 2 + 64 * (word + 1))}`;
const wordAt = (data, word) => `0x${data.slice(2 + 64 * word, 2 + 64 * (word + 1))}`;
const argument = (address) => address.slice(2).toLowerCase().padStart(64, "0");

/** The node answered with a JSON-RPC error rather than failing to answer. */
export class RpcError extends Error {
  constructor(message, { code, data } = {}) {
    super(message);
    this.code = code;
    this.data = data;
  }
}

export function client(url, { retries = 4, wait = 1000 } = {}) {
  async function post(payload) {
    let last;
    for (let attempt = 0; attempt <= retries; attempt++) {
      if (attempt > 0) await sleep(wait * 2 ** (attempt - 1));
      try {
        const response = await fetch(url, {
          method: "POST",
          headers: { "content-type": "application/json", "user-agent": "brainchain-validators" },
          body: JSON.stringify(payload),
          signal: AbortSignal.timeout(20_000),
        });
        if (!response.ok) throw new Error(`HTTP ${response.status}`);
        return await response.json();
      } catch (error) {
        last = error;
      }
    }
    // The URL may carry a key in its path.
    throw new Error(`${new URL(url).host} did not answer: ${last?.message ?? last}`);
  }

  async function rpc(method, params = []) {
    const body = await post({ jsonrpc: "2.0", id: 1, method, params });
    if (body.error) throw new RpcError(body.error.message ?? JSON.stringify(body.error), body.error);
    return body.result;
  }

  async function batch(calls) {
    const out = [];
    for (let i = 0; i < calls.length; i += BATCH) {
      const page = calls.slice(i, i + BATCH);
      const body = await post(page.map(([method, params], id) => ({ jsonrpc: "2.0", id, method, params })));
      if (!Array.isArray(body)) throw new RpcError(body.error?.message ?? "the node does not take batches");
      const byId = new Map(body.map((answer) => [answer.id, answer]));
      for (const [id, [method]] of page.entries()) {
        const answer = byId.get(id);
        if (!answer || answer.error) throw new RpcError(answer?.error?.message ?? `no answer to ${method}`);
        out.push(answer.result);
      }
    }
    return out;
  }

  return { rpc, batch };
}

/** One event's logs in [from, to], a page at a time; a page the node refuses is split in half, and the next one may grow again. */
export async function logs(parent, address, topic, from, to) {
  const out = [];
  let start = from;
  let span = LOG_PAGE;
  while (start <= to) {
    const end = Math.min(start + span - 1, to);
    try {
      out.push(...(await parent.rpc("eth_getLogs", [{ address, topics: [topic], fromBlock: hex(start), toBlock: hex(end) }])));
      start = end + 1;
      span = Math.min(span * 2, LOG_PAGE);
    } catch (error) {
      if (!(error instanceof RpcError) || span === 1) throw error;
      span = Math.ceil(span / 2);
    }
  }
  return out;
}

/** A block at or shortly before `time`, found from the chain's own pace. */
export async function blockBefore(parent, time, low, head) {
  let [number, at] = [Number(head.number), Number(head.timestamp)];
  const first = await parent.rpc("eth_getBlockByNumber", [hex(low), false]);
  if (Number(first.timestamp) >= time) return low;
  let pace = (number - low) / (at - Number(first.timestamp));
  while (at > time) {
    const next = Math.max(low, Math.floor(number - (at - time + 600) * pace));
    const block = await parent.rpc("eth_getBlockByNumber", [hex(next), false]);
    pace = Math.max(pace, (number - next) / (at - Number(block.timestamp)));
    [number, at] = [next, Number(block.timestamp)];
  }
  return number;
}

/** Each assertion event with its sender and time, both read from the block: some RPCs fill a log's blockTimestamp with zero. */
export async function readEvents(parent, raw) {
  const numbers = [...new Set(raw.map((log) => log.blockNumber))];
  const blocks = await parent.batch(numbers.map((number) => ["eth_getBlockByNumber", [number, true]]));
  const times = new Map(blocks.map((block) => [block.number, Number(block.timestamp)]));
  const senders = new Map(blocks.flatMap((block) => block.transactions.map((tx) => [tx.hash, tx.from.toLowerCase()])));
  return raw.map((log) => {
    const event = {
      kind: log.topics[0] === CREATED ? "posted" : "confirmed",
      assertion: log.topics[1],
      by: senders.get(log.transactionHash),
      time: times.get(log.blockNumber),
    };
    if (event.kind === "confirmed") return event;
    // AssertionInputs is static: afterState starts at word 13 with its block hash and send root.
    return { ...event, parent: log.topics[2], blockHash: wordAt(log.data, 13), sendRoot: wordAt(log.data, 14) };
  });
}

export function summarize(events) {
  const validators = new Map();
  const children = new Map();
  for (const event of events) {
    if (!validators.has(event.by)) validators.set(event.by, { posted: 0, confirmed: 0, days: new Set(), last: 0 });
    const validator = validators.get(event.by);
    validator[event.kind]++;
    validator.days.add(day(event.time));
    validator.last = Math.max(validator.last, event.time);
    if (event.kind === "posted") children.set(event.parent, (children.get(event.parent) ?? new Set()).add(event.assertion));
  }
  return {
    validators,
    days: new Set(events.map((event) => day(event.time))),
    rivals: [...children].filter(([, assertions]) => assertions.size > 1).map(([parent, assertions]) => ({ parent, assertions: [...assertions] })),
  };
}

/** Assertions whose block or send root the node does not have. Nitro keeps the send root in the block's extraData. */
export async function compare(node, events) {
  if ((await node.rpc("eth_syncing")) !== false) throw new Error("your node is still catching up; run this again once it has");
  const posted = events.filter((event) => event.kind === "posted");
  const blocks = await node.batch(posted.map((event) => ["eth_getBlockByHash", [event.blockHash, false]]));
  return posted.filter((event, i) => blocks[i]?.extraData?.toLowerCase() !== event.sendRoot);
}

export function findings({ paused, open, allowed, summary, wanted, unknown = [] }) {
  const out = [];
  if (paused) out.push("the rollup is paused: no assertion can be posted or confirmed");
  for (const { parent, assertions } of summary.rivals) out.push(`${assertions.length} rival assertions on ${parent}: validators disagree`);
  for (const { assertion } of unknown) out.push(`your node does not have the state asserted in ${assertion}`);
  if (!wanted) return out;
  if (!open && !allowed.includes(wanted)) out.push(`${wanted} is not on the allowlist`);
  const missed = [...summary.days].filter((date) => !summary.validators.get(wanted)?.days.has(date)).sort();
  if (summary.days.size === 0) out.push("no assertion in the window, so there was nothing to check");
  if (missed.length > 0) out.push(`${wanted} posted or confirmed nothing on ${missed.length} of ${summary.days.size} days with assertions, first ${missed[0]}`);
  return out;
}

export function parse(argv) {
  const options = { network: "mainnet", days: 30 };
  for (let i = 0; i < argv.length; i += 2) {
    const [flag, value] = [argv[i], argv[i + 1]];
    if (!["--network", "--days", "--validator", "--node", "--rpc"].includes(flag)) throw new Error(`Unknown option ${flag}`);
    if (value === undefined) throw new Error(`${flag} needs a value`);
    options[flag.slice(2)] = value;
  }
  if (!Object.hasOwn(PARENTS, options.network)) throw new Error(`Unknown network ${options.network}: use mainnet or testnet`);
  options.days = Number(options.days);
  if (!Number.isInteger(options.days) || options.days < 1) throw new Error("--days must be a whole number of at least 1");
  if (options.validator !== undefined && !/^0x[0-9a-fA-F]{40}$/.test(options.validator)) throw new Error("--validator must be an address");
  options.validator = options.validator?.toLowerCase();
  for (const flag of ["node", "rpc"]) {
    if (options[flag] !== undefined && !/^https?:\/\//.test(options[flag])) throw new Error(`--${flag} must be an http or https URL`);
  }
  return options;
}

const ether = (wei) => (Number(wei) / 1e18).toString();
const minute = (time) => new Date(time * 1000).toISOString().replace(/:\d\d\.\d+Z$/, "Z");

async function main(options) {
  const deployment = JSON.parse(await readFile(new URL(`../deployments/${options.network}.json`, import.meta.url), "utf8"));
  const network = PARENTS[options.network];
  const rollup = deployment.rollup;
  const parent = client(options.rpc ?? network.rpc);

  const chainId = Number(await parent.rpc("eth_chainId"));
  if (chainId !== network.chainId) throw new Error(`the RPC is chain ${chainId}, expected ${network.chainId}`);
  const head = await parent.rpc("eth_getBlockByNumber", ["latest", false]);
  const [number, now] = [Number(head.number), Number(head.timestamp)];
  const call = (name, address) => parent.rpc("eth_call", [{ to: rollup, data: CALLS[name] + (address ? argument(address) : "") }, head.number]);

  const list = await call("getValidators");
  const allowed = Array.from({ length: Number(wordAt(list, 1)) }, (_, i) => addressAt(list, 2 + i).toLowerCase());
  const open = BigInt(await call("validatorWhitelistDisabled")) === 1n;
  const paused = BigInt(await call("paused")) === 1n;

  const since = now - options.days * DAY;
  const from = await blockBefore(parent, since, network.deployedAt, head);
  // Asked for both events at once, the public RPC serves 100,000 blocks a query instead of 10,000,000.
  const raw = [...(await logs(parent, rollup, CREATED, from, number)), ...(await logs(parent, rollup, CONFIRMED, from, number))];
  const events = (await readEvents(parent, raw)).filter((event) => event.time >= since);
  const summary = summarize(events);
  const unknown = options.node ? await compare(client(options.node), events) : undefined;

  const posted = events.filter((event) => event.kind === "posted");
  console.log(`${deployment.network}, rollup ${rollup} on ${network.name}, block ${number} (${minute(now)})`);
  console.log(open ? "Anyone with the stake may validate." : `Allowed to validate: ${allowed.length}`);
  for (const address of new Set([...allowed, ...summary.validators.keys(), ...(options.validator ? [options.validator] : [])])) {
    const did = summary.validators.get(address);
    const staked = BigInt(await call("isStaked", address)) === 1n ? `${ether(BigInt(await call("amountStaked", address)))} WETH staked` : "no stake";
    console.log(`  ${address}  ${open || allowed.includes(address) ? "" : "not on the allowlist, "}${staked}`);
    console.log(
      did
        ? `    ${did.posted} posted, ${did.confirmed} confirmed, on ${did.days.size} of ${summary.days.size} days with assertions, last ${minute(did.last)}`
        : `    nothing posted or confirmed in the last ${options.days} days`,
    );
  }
  console.log(`Assertions in the last ${options.days} days: ${posted.length} posted, ${events.length - posted.length} confirmed`);
  console.log(
    unknown
      ? `Your node has the block and send root of ${posted.length - unknown.length} of ${posted.length}`
      : "Not compared with a node: pass --node with a BrainChain node of your own",
  );

  const found = findings({ paused, open, allowed, summary, wanted: options.validator, unknown });
  for (const finding of found) console.log(`FAIL ${finding}`);
  return found.length > 0 ? 1 : 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    process.exitCode = await main(parse(process.argv.slice(2)));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 2;
  }
}
