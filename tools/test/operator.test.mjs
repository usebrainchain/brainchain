import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { test } from "node:test";
import { amount, findings, identify, MODULES, parse, print, readModule, readSafe, readTimelock, refused, totals } from "../operator.mjs";
import { RpcError } from "../validators.mjs";

const at = (byte) => `0x${byte.repeat(20)}`;
const [SAFE, OTHER_SAFE, KEY, STRANGER, PAYEE, MODULE, TIMELOCK] = ["5a", "5b", "0e", "e5", "9a", "30", "71"].map(at);
const USDG = "0x5fc5360d0400a0fd4f2af552add042d716f1d168";
const ETH = at("00");
const SENTINEL = `0x${"0".repeat(39)}1`;
const word = (n) => BigInt(n).toString(16).padStart(64, "0");
const revert = () => {
  throw new RpcError("execution reverted", { code: 3 });
};

const artifact = (name) => new URL(`../../out/${name}.sol/${name}.json`, import.meta.url);
const built = (name) => JSON.parse(readFileSync(artifact(name), "utf8")).deployedBytecode;
const skip = !process.env.CI && !existsSync(artifact("CappedTransferModuleV2")) && "run forge build first";

/** The built module's code with its immutables filled in, as a deployment writes them. */
function deployed(name, values, change = () => {}) {
  const bytes = Buffer.from(built(name).object.slice(2), "hex");
  for (const [key, offsets] of Object.entries(MODULES[name].immutables)) {
    for (const offset of offsets) bytes.write(word(values[key] ?? 1), offset, "hex");
  }
  change(bytes);
  return `0x${bytes.toString("hex")}`;
}

/** A chain whose contracts are maps from selector to an answer. */
function chain(contracts, { code = {}, logs = [] } = {}) {
  return {
    rpc: async (method, [first] = []) => {
      if (method === "eth_getCode") return code[first] ?? "0x";
      if (method === "eth_blockNumber") return "0x64";
      if (method === "eth_getLogs") return logs.filter((log) => log.topics[0] === first.topics[0]);
      const answer = contracts[first.to.toLowerCase()]?.[first.data.slice(0, 10)];
      if (answer === undefined) return revert();
      return typeof answer === "function" ? answer(first) : `0x${word(answer)}`;
    },
  };
}

const capped = ({ operator = KEY, day = 5, today = 2, window = 12, spent = 4, left = 3, send = revert } = {}) => ({
  "0x570ca735": operator,
  "0x66d003ac": PAYEE,
  "0xeb339391": day,
  "0xce428b63": window,
  "0xf059cf2b": today,
  "0xdb1f237f": spent,
  "0x16e64048": left,
  "0xa52c101e": send,
});

const safeWith = (pages, { owners = [at("01"), at("02")], threshold = 2, direct = revert } = {}) => ({
  "0xa0e67e2b": () => `0x${word(32)}${word(owners.length)}${owners.map(word).join("")}`,
  "0xe75235b8": threshold,
  "0xcc2f8452": ({ data }) => {
    const { modules, next } = pages[`0x${data.slice(34, 74)}`];
    return `0x${word(64)}${word(next)}${word(modules.length)}${modules.map(word).join("")}`;
  },
  "0x468721a7": direct,
});

test("each fingerprint is the module this repository builds", { skip }, () => {
  for (const [name, { immutables }] of Object.entries(MODULES)) {
    if (name === "FeeShareTransferModule") continue;
    const references = built(name).immutableReferences;
    const offsets = Object.keys(references).sort((a, b) => a - b).map((id) => references[id].map(({ start }) => start));
    assert.deepEqual(Object.values(immutables), offsets, name);
    const known = identify(deployed(name, { SAFE }));
    assert.equal(known?.name, name);
    assert.equal(known.values.SAFE, BigInt(SAFE));
  }
});

test("another compiler metadata hash is the same module, one other byte is not", { skip }, () => {
  const name = "CappedTransferModuleV2";
  assert.equal(identify(deployed(name, {}, (bytes) => (bytes[bytes.length - 20] ^= 1)))?.name, name);
  assert.equal(identify(deployed(name, {}, (bytes) => (bytes[100] ^= 1))), undefined);
  assert.equal(identify("0x"), undefined);
  assert.equal(identify("0x6000"), undefined);
});

test("code that shows one safe and acts on another is not a known module", { skip }, () => {
  const [, second] = MODULES.CappedTransferModuleV2.immutables.SAFE;
  const code = deployed("CappedTransferModuleV2", { SAFE }, (bytes) => bytes.write(word(OTHER_SAFE), second, "hex"));
  assert.equal(identify(code), undefined);
});

test("a capped module is read with its caps, its recipient and a refused send", { skip }, async () => {
  const tried = [];
  const send = ({ from, data }) => {
    tried.push([from, BigInt(`0x${data.slice(10, 74)}`)]);
    return revert();
  };
  const code = { [MODULE]: deployed("CappedTransferModuleV2", { SAFE, TOKEN: USDG }) };
  const module = await readModule(chain({ [MODULE]: capped({ send }) }, { code }), MODULE, KEY);
  assert.deepEqual(module, {
    address: MODULE,
    name: "CappedTransferModuleV2",
    safe: SAFE,
    operator: KEY,
    token: USDG,
    recipient: PAYEE,
    day: { cap: 5n, spent: 2n },
    window: { cap: 12n, spent: 4n },
    left: 3n,
    overRefused: true,
  });
  assert.deepEqual(tried, [[KEY, 4n]]);
});

test("the first capped module has a daily cap only", { skip }, async () => {
  const code = { [MODULE]: deployed("CappedTransferModule", { SAFE, TOKEN: USDG, OPERATOR: KEY }) };
  const contract = { "0x66d003ac": PAYEE, "0x355274ea": 9, "0xf059cf2b": 1, "0x16e64048": 8 };
  const module = await readModule(chain({ [MODULE]: contract }, { code }), MODULE, KEY);
  assert.deepEqual([module.operator, module.day, module.window, module.overRefused], [KEY, { cap: 9n, spent: 1n }, undefined, true]);
});

test("a fee share module names its fraction and its fixed recipient", { skip }, async () => {
  const code = { [MODULE]: deployed("FeeShareModule", { SAFE, LOCK: PAYEE, OPERATOR: STRANGER, SHARE_NUMERATOR: 1, SHARE_DENOMINATOR: 6 }) };
  const module = await readModule(chain({ [MODULE]: { "0x8749034e": 70 } }, { code }), MODULE, KEY);
  assert.deepEqual([module.share, module.recipient, module.operator, module.left, module.token], [[1n, 6n], PAYEE, STRANGER, 70n, ETH]);
  assert.equal(module.othersRefused, true);
});

test("a module that lets a send over its limit, or a stranger's send, through is a finding", { skip }, async () => {
  const code = { [MODULE]: deployed("CappedTransferModuleV2", { SAFE, TOKEN: USDG }) };
  const open = chain({ [MODULE]: capped({ operator: STRANGER, send: () => "0x" }) }, { code });
  const module = await readModule(open, MODULE, KEY);
  assert.deepEqual([module.overRefused, module.othersRefused], [false, false]);
  const found = findings({ safes: [{ ...good, modules: [module] }], timelocks: [], operator: KEY });
  assert.match(found.join("\n"), /does not refuse a send above its limit\n.*takes a send from 0x0e/);
});

test("every page of a safe's modules is read", async () => {
  const [one, two] = [at("11"), at("12")];
  const pages = { [SENTINEL]: { modules: [one], next: one }, [one]: { modules: [two], next: SENTINEL } };
  const safe = await readSafe(chain({ [SAFE]: safeWith(pages) }), SAFE, KEY);
  assert.deepEqual(safe.modules, [{ address: one }, { address: two }]);
  assert.deepEqual([safe.owners.length, safe.threshold, safe.directRefused], [2, 2, true]);
});

test("a safe that takes a call from the key itself says so", async () => {
  const pages = { [SENTINEL]: { modules: [], next: SENTINEL } };
  const safe = await readSafe(chain({ [SAFE]: safeWith(pages, { direct: 1 }) }), SAFE, KEY);
  assert.equal(safe.directRefused, false);
});

test("only a revert counts as a refusal", async () => {
  const failing = (error) => ({ rpc: async () => { throw error; } });
  assert.equal(await refused(failing(new RpcError("execution reverted: GS104")), KEY, SAFE, "0x"), true);
  assert.equal(await refused(failing(new RpcError("GS104", { code: 3 })), KEY, SAFE, "0x"), true);
  await assert.rejects(refused(failing(new RpcError("rate limited", { code: -32005 })), KEY, SAFE, "0x"), /rate limited/);
  await assert.rejects(refused(failing(new Error("the node did not answer: revert")), KEY, SAFE, "0x"), /did not answer/);
});

const GRANTED = "0x2f8788117e7eff1d82e926ec794901d17c78024a50270940304540a733656f0d";
const REVOKED = "0xf6391f5c32d9c69d2a47ea670b442974b53935d1edc7fd64eb21e047a839171b";
const ADMIN = `0x${"0".repeat(64)}`;
const EXECUTE = "0xd8aa0f3194971a2a116679f7c2090f6939c8d4e01a2a8d7e41d55e5351469e63";
const event = (kind, role, holder, block, index = 0) => ({
  topics: [kind, role, `0x${word(holder)}`],
  blockNumber: `0x${block.toString(16)}`,
  logIndex: `0x${index.toString(16)}`,
});
const timelock = (logs, has = () => `0x${word(1)}`) => readTimelock(chain({ [TIMELOCK]: { "0x91d14854": has, "0xf27a0c92": 172_800 } }, { logs }), TIMELOCK, 0);

test("roles are replayed in order, a grant after a revoke included", async () => {
  const { holders, delay } = await timelock([
    event(GRANTED, ADMIN, TIMELOCK, 1),
    event(GRANTED, EXECUTE, STRANGER, 2),
    event(REVOKED, EXECUTE, STRANGER, 3),
    event(GRANTED, EXECUTE, KEY, 9, 11),
    event(REVOKED, EXECUTE, KEY, 9, 2),
  ]);
  assert.deepEqual([[...holders.execute], [...holders.admin], delay], [[KEY], [TIMELOCK], 172_800]);
});

test("a role history that is cut short, unknown or contradicted is not trusted", async () => {
  await assert.rejects(timelock([event(GRANTED, EXECUTE, SAFE, 5)]), /incomplete/);
  await assert.rejects(timelock([event(GRANTED, ADMIN, TIMELOCK, 1), event(GRANTED, `0x${word(7)}`, KEY, 2)]), /does not know/);
  await assert.rejects(timelock([event(GRANTED, ADMIN, TIMELOCK, 1)], () => `0x${word(0)}`), /contradicts/);
});

const good = { address: SAFE, owners: [at("01"), at("02")], threshold: 2, modules: [], directRefused: true };
const roles = (changes = {}) => ({
  address: TIMELOCK,
  delay: 172_800,
  holders: { admin: new Set([TIMELOCK]), propose: new Set([SAFE]), cancel: new Set([SAFE]), execute: new Set([SAFE]), ...changes },
});
const module = { address: MODULE, name: "CappedTransferModuleV2", safe: SAFE, operator: KEY, token: USDG, recipient: PAYEE, day: { cap: 5n, spent: 0n }, window: { cap: 12n, spent: 0n }, overRefused: true };

test("each thing that would widen the key's reach is a finding of its own", () => {
  const check = (safe, lock = roles()) => findings({ safes: [{ ...good, ...safe }], timelocks: [lock], operator: KEY });
  assert.deepEqual(check({ modules: [module] }), []);
  // The page allows the operator the executor seat: it can run only what the Safe scheduled.
  assert.deepEqual(check({}, roles({ execute: new Set([SAFE, KEY]) })), []);
  const cases = [
    [check({ threshold: 1 }), /needs only 1 signature/],
    [check({ owners: [at("01"), KEY] }), /is an owner/],
    [check({ directRefused: false }), /past every module/],
    [check({ modules: [{ address: MODULE }] }), /not a module this tool knows/],
    [check({ modules: [{ ...module, safe: OTHER_SAFE }] }), /acts on 0x5b/],
    [check({ modules: [{ ...module, overRefused: false }] }), /above its limit/],
    [check({ modules: [{ ...module, othersRefused: false }] }), /not its operator/],
    [check({}, { ...roles(), delay: 172_799 }), /less than 48/],
    [check({}, roles({ admin: new Set([TIMELOCK, STRANGER]) })), /can administer/],
    [check({}, roles({ propose: new Set([SAFE, KEY]) })), /can propose on/],
    [check({}, roles({ cancel: new Set([STRANGER]) })), /can cancel on/],
  ];
  for (const [found, expected] of cases) {
    assert.equal(found.length, 1, String(expected));
    assert.match(found[0], expected);
  }
});

test("totals add the key's own caps for each asset", () => {
  const modules = [module, { ...module, day: { cap: 2n }, window: { cap: 3n } }, { ...module, token: ETH }, { ...module, operator: STRANGER }, { ...module, day: undefined, window: undefined, share: [1n, 6n] }, { address: MODULE }];
  assert.deepEqual(totals([{ modules }], KEY), new Map([[USDG, { day: 7n, window: 15n }], [ETH, { day: 5n, window: 12n }]]));
  for (const order of [[module, { ...module, window: undefined }], [{ ...module, window: undefined }, module]]) {
    assert.deepEqual(totals([{ modules: order }], KEY).get(USDG), { day: 10n, window: undefined });
  }
});

test("amounts keep every digit", () => {
  assert.equal(amount(27_787_703n, USDG), "27.787703 USDG");
  assert.equal(amount(10_000_000n, USDG), "10 USDG");
  assert.equal(amount(0n, ETH), "0 ETH");
  assert.equal(amount(1n, ETH), "0.000000000000000001 ETH");
  assert.equal(amount(5n, PAYEE), `5 units of ${PAYEE}`);
});

test("the report names another caller and unknown code", () => {
  const safe = { ...good, modules: [{ ...module, operator: STRANGER }, { address: OTHER_SAFE }] };
  const text = print({ name: "BrainChain", safes: [safe], timelocks: [roles()] }, KEY).join("\n");
  assert.match(text, new RegExp(`pays ${PAYEE}, called by ${STRANGER}`));
  assert.match(text, new RegExp(`${OTHER_SAFE}  unknown code`));
  assert.match(text, /0\.000005 USDG a day/);
  assert.match(text, new RegExp(`may execute: ${SAFE}`));
});

test("options are checked before anything is read", () => {
  assert.equal(parse([]).operator, "0x70c665780e43ba1496a4e691e408f24844db58ec");
  assert.equal(parse(["--operator", at("AB")]).operator, at("ab"));
  assert.equal(parse(["--base-rpc", "http://localhost:1"])["base-rpc"], "http://localhost:1");
  for (const bad of [["--operator", "0x12"], ["--base-rpc", "localhost"], ["--rpc", "http://x"], ["--operator"]]) assert.throws(() => parse(bad));
});
