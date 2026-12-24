#!/usr/bin/env node
// What BrainChain's operator key can do without the owners, read from the
// Safes and timelocks on BrainChain, Robinhood Chain and Base.
//
//   node tools/operator.mjs                          the key BrainChain's operator uses
//   node tools/operator.mjs --operator 0x…           another key
//   node tools/operator.mjs --base-rpc https://…     another RPC; also --brainchain-rpc and --robinhood-rpc
//
// Exit 0: nothing wrong. 1: a finding, printed as FAIL. 2: something could not be read.
//
// Nothing is signed or sent: refusals are tried with eth_call.

import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { pathToFileURL } from "node:url";
import { client, logs, RpcError } from "./validators.mjs";

const OPERATOR = "0x70c665780e43ba1496a4e691e408f24844db58ec";
const ZERO = `0x${"0".repeat(40)}`;
const SENTINEL = `0x${"0".repeat(39)}1`;
const DELAY = 172_800;

const TOKENS = {
  "0x833589fcd6edb6e08f4c7c32d4f71b54bda02913": { symbol: "USDC", decimals: 6 },
  "0x5fc5360d0400a0fd4f2af552add042d716f1d168": { symbol: "USDG", decimals: 6 },
  "0x8ebfece96c0aef7fd23425d846a302a552c8c451": { symbol: "USDG", decimals: 6 },
  [ZERO]: { symbol: "ETH", decimals: 18 },
};

// The Safe modules in src/safe. `code` is the SHA-256 of the runtime code with its immutables zeroed and the
// compiler's metadata cut off; `immutables` says where each one sits, in the order the source declares them.
// FeeShareTransferModule's source is on the buyback-module branch.
export const MODULES = {
  CappedTransferModule: {
    code: "64a0f406bc831d1ee2111bde100fa3cdf33bbe10041e7cb05986fc6178093271",
    immutables: { SAFE: [361, 519, 702, 1154], TOKEN: [322, 1201], OPERATOR: [400, 834] },
  },
  CappedTransferModuleV2: {
    code: "14d0dff12bd2e721f8d778fdce93b2c14135288066ce386730d4ba49e278ea17",
    immutables: { SAFE: [451, 707, 918, 1861, 1978, 2348, 2451], TOKEN: [412, 1759, 2025] },
  },
  FeeShareModule: {
    code: "1a49085e3b7d5289969f7bd71ed3e369b11d73d14b54792fbb2acdf6af4b5281",
    immutables: {
      SAFE: [431, 1179, 1324],
      LEDGER: [306, 816],
      FEE_TOKEN: [345, 666],
      INCOME: [185, 706],
      LOCK: [517, 1106, 1371],
      OPERATOR: [470, 961],
      SHARE_NUMERATOR: [253, 782],
      SHARE_DENOMINATOR: [384, 748],
    },
  },
  FeeShareTransferModule: {
    code: "58ed823635492f051cfaa8920d3d5ce26550d8cd2ffd8aa651b00d1eeed2753e",
    immutables: {
      SAFE: [517, 921],
      LEDGER: [371, 1269],
      FEE_TOKEN: [431, 1185],
      INCOME: [211, 1225],
      RECIPIENT: [279, 849],
      OPERATOR: [595, 656],
      SHARE_NUMERATOR: [318, 1457],
      SHARE_DENOMINATOR: [470, 1424],
      BASELINE: [556, 1378, 1493],
    },
  },
};

const CALLS = {
  getOwners: "0xa0e67e2b",
  getThreshold: "0xe75235b8",
  getModulesPaginated: "0xcc2f8452",
  execTransactionFromModule: "0x468721a7",
  operator: "0x570ca735",
  recipient: "0x66d003ac",
  cap: "0x355274ea",
  dailyCap: "0xeb339391",
  windowCap: "0xce428b63",
  spentToday: "0xf059cf2b",
  spentInWindow: "0xdb1f237f",
  left: "0x16e64048",
  due: "0x8749034e",
  send: "0xa52c101e",
  take: "0x4fd9efc4",
  passAndPair: "0xf6c83174",
  getMinDelay: "0xf27a0c92",
  hasRole: "0x91d14854",
};

const ACTION = {
  CappedTransferModule: CALLS.send,
  CappedTransferModuleV2: CALLS.send,
  FeeShareModule: CALLS.passAndPair,
  FeeShareTransferModule: CALLS.take,
};

const GRANTED = "0x2f8788117e7eff1d82e926ec794901d17c78024a50270940304540a733656f0d";
const REVOKED = "0xf6391f5c32d9c69d2a47ea670b442974b53935d1edc7fd64eb21e047a839171b";
const ROLES = {
  admin: `0x${"0".repeat(64)}`,
  propose: "0xb09aa5aeb3702cfd50b6b62bc4532604938f21248a27a1d5ca736082b6819cc1",
  cancel: "0xfd643c72710c63c0180259aba6b2d05451e3591a24e58b62239378085726f783",
  execute: "0xd8aa0f3194971a2a116679f7c2090f6939c8d4e01a2a8d7e41d55e5351469e63",
};

const word = (value) => BigInt(value).toString(16).padStart(64, "0");
const wordAt = (data, i) => BigInt(`0x${data.slice(2 + 64 * i, 2 + 64 * (i + 1))}`);
const address = (value) => `0x${word(value).slice(24)}`;
const list = (data, at) => Array.from({ length: Number(wordAt(data, at)) }, (_, i) => address(wordAt(data, at + 1 + i)));

/** The module this code was built from, with its immutables, or undefined for code we do not know. */
export function identify(code) {
  const bytes = Buffer.from(code.slice(2), "hex");
  if (bytes.length < 2) return undefined;
  const end = bytes.length - bytes.readUInt16BE(bytes.length - 2) - 2;
  for (const [name, { code: expected, immutables }] of Object.entries(MODULES)) {
    const offsets = Object.values(immutables).flat();
    if (offsets.some((at) => at + 32 > end)) continue;
    const blank = Buffer.from(bytes.subarray(0, end));
    for (const at of offsets) blank.fill(0, at, at + 32);
    if (createHash("sha256").update(blank).digest("hex") !== expected) continue;
    const values = {};
    for (const [key, copies] of Object.entries(immutables)) {
      const found = new Set(copies.map((at) => bytes.toString("hex", at, at + 32)));
      // The compiler writes one value everywhere. Copies that differ could show one Safe and act on another.
      if (found.size > 1) return undefined;
      values[key] = BigInt(`0x${[...found][0]}`);
    }
    return { name, values };
  }
  return undefined;
}

const reader = (chain) => async (to, name, ...args) => chain.rpc("eth_call", [{ to, data: CALLS[name] + args.map(word).join("") }, "latest"]);

/** Whether the chain refuses this call. Only a revert counts: an RPC that fails has refused nothing. */
export async function refused(chain, from, to, data) {
  try {
    await chain.rpc("eth_call", [{ from, to, data }, "latest"]);
    return false;
  } catch (error) {
    if (error instanceof RpcError && (error.code === 3 || /revert/i.test(error.message))) return true;
    throw error;
  }
}

export async function readModule(chain, module, by) {
  const known = identify(await chain.rpc("eth_getCode", [module, "latest"]));
  if (!known) return { address: module };
  const read = reader(chain);
  const number = async (name) => BigInt(await read(module, name));
  const { name, values } = known;
  const out = { address: module, name, safe: address(values.SAFE), operator: address(values.OPERATOR ?? (await number("operator"))) };

  if (name.startsWith("FeeShare")) {
    const due = await number("due");
    Object.assign(out, { token: ZERO, recipient: address(values.LOCK ?? values.RECIPIENT), share: [values.SHARE_NUMERATOR, values.SHARE_DENOMINATOR], left: due });
    if (name === "FeeShareTransferModule") out.overRefused = await refused(chain, out.operator, module, ACTION[name] + word(due + 1n));
  } else {
    const v2 = name === "CappedTransferModuleV2";
    Object.assign(out, {
      token: address(values.TOKEN),
      recipient: address(await number("recipient")),
      day: { cap: await number(v2 ? "dailyCap" : "cap"), spent: await number("spentToday") },
      left: await number("left"),
    });
    if (v2) out.window = { cap: await number("windowCap"), spent: await number("spentInWindow") };
    out.overRefused = await refused(chain, out.operator, module, ACTION[name] + word(out.left + 1n));
  }
  if (out.operator !== by) out.othersRefused = await refused(chain, by, module, ACTION[name] + word(1n) + word(2n));
  return out;
}

export async function readSafe(chain, safe, by) {
  const read = reader(chain);
  const owners = list(await read(safe, "getOwners"), 1);
  const modules = [];
  for (let next = SENTINEL; ; ) {
    const page = await read(safe, "getModulesPaginated", next, 50);
    modules.push(...list(page, 2));
    next = address(wordAt(page, 1));
    if (next === SENTINEL || next === ZERO) break;
  }
  const settings = [];
  for (const module of modules) settings.push(await readModule(chain, module, by));
  return {
    address: safe.toLowerCase(),
    owners,
    threshold: Number(wordAt(await read(safe, "getThreshold"), 0)),
    modules: settings,
    // One wei to itself, past every module.
    directRefused: await refused(chain, by, safe, `${CALLS.execTransactionFromModule}${word(by)}${word(1)}${word(128)}${word(0)}${word(0)}`),
  };
}

/** Who holds each role now, replayed from the timelock's own events and checked against its state. */
export async function readTimelock(chain, timelock, from) {
  const read = reader(chain);
  const head = Number(await chain.rpc("eth_blockNumber"));
  const events = [...(await logs(chain, timelock, GRANTED, from, head)), ...(await logs(chain, timelock, REVOKED, from, head))];
  events.sort((a, b) => Number(a.blockNumber) - Number(b.blockNumber) || Number(a.logIndex) - Number(b.logIndex));
  const holders = Object.fromEntries(Object.keys(ROLES).map((role) => [role, new Set()]));
  for (const { topics } of events) {
    const role = Object.keys(ROLES).find((key) => ROLES[key] === topics[1]);
    if (!role) throw new Error(`${timelock} has a role this tool does not know: ${topics[1]}`);
    holders[role][topics[0] === GRANTED ? "add" : "delete"](address(topics[2]));
  }
  // The timelock administers itself from its constructor on, so a history without that is not whole.
  if (!holders.admin.has(timelock.toLowerCase())) throw new Error(`the role history of ${timelock} is incomplete from block ${from}`);
  for (const [role, held] of Object.entries(holders)) {
    for (const holder of held) {
      if (BigInt(await read(timelock, "hasRole", ROLES[role], holder)) !== 1n) throw new Error(`${timelock} contradicts its own events about ${holder}`);
    }
  }
  return { address: timelock.toLowerCase(), delay: Number(wordAt(await read(timelock, "getMinDelay"), 0)), holders };
}

export function findings({ safes, timelocks, operator }) {
  const out = [];
  const trusted = new Set(safes.map(({ address }) => address));
  for (const safe of safes) {
    if (safe.threshold < 2) out.push(`${safe.address} needs only ${safe.threshold} signature`);
    if (safe.owners.includes(operator)) out.push(`${operator} is an owner of ${safe.address}`);
    if (!safe.directRefused) out.push(`${safe.address} lets ${operator} move funds past every module`);
    for (const module of safe.modules) {
      if (!module.name) out.push(`${module.address} on ${safe.address} is not a module this tool knows, so nothing limits it here`);
      else if (module.safe !== safe.address) out.push(`${module.address} is enabled on ${safe.address} but acts on ${module.safe}`);
      if (module.overRefused === false) out.push(`${module.address} does not refuse a send above its limit`);
      if (module.othersRefused === false) out.push(`${module.address} takes a send from ${operator}, which is not its operator`);
    }
  }
  for (const { address: timelock, delay, holders } of timelocks) {
    if (delay < DELAY) out.push(`${timelock} waits ${delay / 3600} hours, less than 48`);
    for (const role of ["admin", "propose", "cancel"]) {
      for (const holder of holders[role]) {
        if (holder !== timelock && !trusted.has(holder)) out.push(`${holder} can ${role === "admin" ? "administer" : role + " on"} ${timelock} and is not one of the Safes`);
      }
    }
  }
  return out;
}

/** The most one key can send per UTC day and per 30 days through capped modules, by asset. A module without a 30-day cap has no such total. */
export function totals(safes, operator) {
  const out = new Map();
  for (const module of safes.flatMap(({ modules }) => modules)) {
    if (module.operator !== operator || !module.day) continue;
    const sum = out.get(module.token) ?? { day: 0n, window: 0n };
    sum.day += module.day.cap;
    sum.window = sum.window === undefined || !module.window ? undefined : sum.window + module.window.cap;
    out.set(module.token, sum);
  }
  return out;
}

export function amount(value, token) {
  const { symbol, decimals } = TOKENS[token] ?? { symbol: `units of ${token}`, decimals: 0 };
  const digits = value.toString().padStart(decimals + 1, "0");
  const cut = digits.length - decimals;
  const fraction = digits.slice(cut).replace(/0+$/, "");
  return `${digits.slice(0, cut)}${fraction && `.${fraction}`} ${symbol}`;
}

const FLAGS = ["--operator", "--brainchain-rpc", "--robinhood-rpc", "--base-rpc"];

export function parse(argv) {
  const options = { operator: OPERATOR };
  for (let i = 0; i < argv.length; i += 2) {
    const [flag, value] = [argv[i], argv[i + 1]];
    if (!FLAGS.includes(flag)) throw new Error(`Unknown option ${flag}`);
    if (value === undefined) throw new Error(`${flag} needs a value`);
    if (flag === "--operator" ? !/^0x[0-9a-fA-F]{40}$/.test(value) : !/^https?:\/\//.test(value)) {
      throw new Error(`${flag} must be ${flag === "--operator" ? "an address" : "an http or https URL"}`);
    }
    options[flag.slice(2)] = flag === "--operator" ? value.toLowerCase() : value;
  }
  return options;
}

export function print({ name, safes, timelocks }, operator) {
  const lines = [name];
  for (const safe of safes) {
    lines.push(`  Safe ${safe.address}, ${safe.threshold} of ${safe.owners.length} owners sign, ${safe.modules.length} ${safe.modules.length === 1 ? "module" : "modules"}`);
    for (const module of safe.modules) {
      lines.push(`    ${module.address}  ${module.name ?? "unknown code"}`);
      if (!module.name) continue;
      const whose = module.operator === operator ? "" : `, called by ${module.operator}`;
      lines.push(`      pays ${module.recipient}${whose}`);
      if (module.share) lines.push(`      ${module.share.join("/")} of a market's fee income, ${amount(module.left, module.token)} due now`);
      if (module.day) lines.push(`      ${amount(module.day.cap, module.token)} a day, ${amount(module.day.spent, module.token)} sent today`);
      if (module.window) lines.push(`      ${amount(module.window.cap, module.token)} in 30 days, ${amount(module.window.spent, module.token)} sent`);
    }
  }
  for (const { address: timelock, delay, holders } of timelocks) {
    lines.push(`  Timelock ${timelock}, ${delay / 3600} hours`);
    for (const role of ["propose", "cancel", "execute"]) lines.push(`    may ${role}: ${[...holders[role]].join(", ") || "nobody"}`);
  }
  return lines;
}

async function main(options) {
  const { contracts, robinhoodChain, rpc } = JSON.parse(await readFile(new URL("../deployments/mainnet.json", import.meta.url), "utf8"));
  const chains = [
    { name: "BrainChain", chainId: 274663, rpc: options["brainchain-rpc"] ?? rpc, safes: [contracts.AdminSafe], timelocks: [[contracts.AdminTimelock, 0]] },
    {
      name: "Robinhood Chain",
      chainId: 4663,
      rpc: options["robinhood-rpc"] ?? "https://rpc.mainnet.chain.robinhood.com",
      safes: [robinhoodChain.TreasurySafe],
      timelocks: [[robinhoodChain.RollupAdminTimelock, 97_000_000]],
    },
    {
      name: "Base",
      chainId: 8453,
      rpc: options["base-rpc"] ?? "https://mainnet.base.org",
      safes: ["0x55B3597f285652f4569243721bD25F12Afc438D2", "0x2133fB57664d3a5A7b70209B2a86Def9Fd605E57"],
      timelocks: [],
    },
  ];
  const { operator } = options;
  const read = await Promise.all(
    chains.map(async ({ name, chainId, rpc: url, safes, timelocks }) => {
      const chain = client(url);
      const id = Number(await chain.rpc("eth_chainId"));
      if (id !== chainId) throw new Error(`the ${name} RPC is chain ${id}, expected ${chainId}`);
      const out = { name, safes: [], timelocks: [] };
      for (const safe of safes) out.safes.push(await readSafe(chain, safe, operator));
      for (const [timelock, from] of timelocks) out.timelocks.push(await readTimelock(chain, timelock, from));
      return out;
    }),
  );

  console.log(`Operator ${operator}\n`);
  for (const chain of read) {
    console.log(print(chain, operator).join("\n"));
    for (const [token, { day, window }] of totals(chain.safes, operator)) {
      console.log(`  Its capped modules let the operator send at most ${amount(day, token)} a day${window === undefined ? "" : ` and ${amount(window, token)} in 30 days`}`);
    }
    const roles = chain.timelocks.flatMap(({ holders }) => Object.keys(holders).filter((role) => holders[role].has(operator)));
    if (chain.timelocks.length > 0) console.log(`  The operator ${roles.length > 0 ? `may ${roles.join(" and ")} on the timelock` : "holds no role on the timelock"}`);
    console.log("");
  }

  const safes = read.flatMap((chain) => chain.safes);
  const tried = safes.flatMap(({ modules }) => modules).filter(({ overRefused }) => overRefused).length;
  console.log(`Tried without sending: ${tried} sends above a limit, all refused by the module`);
  const found = findings({ safes, timelocks: read.flatMap((chain) => chain.timelocks), operator });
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
