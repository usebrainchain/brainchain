// An ERC-8183 job on Base that names BrainChain's evaluator, held to the BrainChain decisions it was settled on.

import {
  formatUnits,
  getAddress,
  hashTypedData,
  isAddressEqual,
  parseAbi,
  parseEventLogs,
  zeroAddress,
  type Address,
  type Hex,
  type PublicClient,
  type TransactionReceipt,
} from "viem";

import { decisionLogAbi } from "./abi.js";
import type { ContractSet } from "./deployments.js";
import { brainFault, clean, errorMessage, verifyDecision, type Check, type Context, type DecisionReport, type JobAppeal } from "./verify.js";

export const JOB_CHAIN = 8453;
/** The job contract, BrainChain's evaluator and its appeal hook. docs/erc8183-evaluator.md describes them. */
export const JOBS: Address = "0x81B74E2A0f999C41bCE4C54888A66C8eBBC959e2";
export const EVALUATOR: Address = "0x1706ed5B7acFdC0540b36D85369B0B3A51651B55";
export const APPEAL_HOOK: Address = "0xEc4FD1F96FddC08088Ac997267d6F33925729dA9";

// Public RPCs cap how many blocks one log query spans, each at its own number.
const LOG_SPAN = 50_000n;
const MIN_LOG_SPAN = 500n;
const BLOCK_SECONDS = 2n;
const YES: Hex = `0x${"0".repeat(63)}1`;

const JOB_STATUS = ["open", "funded", "submitted", "completed", "rejected", "expired"] as const;

const jobsAbi = parseAbi([
  "function getJob(uint256 jobId) view returns ((address client, uint8 status, address provider, uint48 expiredAt, address evaluator, uint48 submittedAt, uint256 budget, address hook, address paymentToken, uint256 providerAgentId, string description, uint256 settledAmount, address payoutReceiver))",
  "event JobCompleted(uint256 indexed jobId, address indexed evaluator, bytes32 reason)",
  "event JobRejected(uint256 indexed jobId, address indexed rejector, bytes32 reason)",
  "event PaymentReleased(uint256 indexed jobId, address indexed recipient, uint256 amount)",
  "event Refunded(uint256 indexed jobId, address indexed client, uint256 amount)",
]);
const evaluatorAbi = parseAbi([
  "function minConfidenceBps() view returns (uint16)",
  "function judgmentOf(address jobContract, uint256 jobId) view returns ((bool decided, bool completes, address signer, uint256 decisionId, bytes32 digest))",
  "event Decided(address indexed jobContract, uint256 indexed jobId, uint256 indexed decisionId, bool appeal, bool completes, uint16 confidenceBps)",
  "event Settled(address indexed jobContract, uint256 indexed jobId, uint256 indexed decisionId, bool completed)",
]);
const hookAbi = parseAbi([
  "function holdOf(uint256 jobId) view returns ((uint8 stage, bool completes, uint32 window, uint32 rulingPeriod, address token, uint256 bond, bytes32 deliverable, uint64 decidedAt, uint64 appealedAt, address appellant))",
  "event BondSettled(uint256 indexed jobId, address indexed to, uint256 bond)",
]);
const tokenAbi = parseAbi(["event Transfer(address indexed from, address indexed to, uint256 value)", "function symbol() view returns (string)", "function decimals() view returns (uint8)"]);

const DOMAIN = { name: "BrainChain ERC-8183 Evaluator", version: "1", chainId: JOB_CHAIN, verifyingContract: EVALUATOR } as const;
const DECISION_TYPES = {
  Decision: [
    { name: "jobContract", type: "address" },
    { name: "jobId", type: "uint256" },
    { name: "deliverable", type: "bytes32" },
    { name: "appeal", type: "bool" },
    { name: "accept", type: "bool" },
    { name: "confidenceBps", type: "uint16" },
    { name: "logChainId", type: "uint256" },
    { name: "decisionLog", type: "address" },
    { name: "decisionId", type: "uint256" },
  ],
} as const;

export interface JobReport {
  job: {
    id: string;
    contract: Address;
    status: (typeof JOB_STATUS)[number];
    client: Address;
    provider: Address;
    /** In the token's smallest units. */
    budget: string;
    token: Address;
    symbol?: string;
    decimals?: number;
    deliverable: Hex;
    /** The transaction on Base that settled the job. */
    settledIn?: Hex;
  };
  /** What Base says of the job. */
  checks: Check[];
  /** The BrainChain decisions the evaluator applied to the job, the first and then any ruling, each checked as a decision is. */
  decisions: (DecisionReport & { set: string; role: "first decision" | "ruling" })[];
}

const short = (value: string) => `${value.slice(0, 6)}…${value.slice(-4)}`;
const percent = (bps: number) => `${bps / 100}%`;
const utc = (seconds: bigint) => `${new Date(Number(seconds) * 1000).toISOString().replace("T", " ").slice(0, 19)} UTC`;
const does = (completes: boolean) => (completes ? "completes the job" : "rejects the job");

/** How to show amounts of a token. Only for display, so one that does not answer is shown by its address. */
export async function tokenOf(client: PublicClient, address: Address): Promise<{ symbol?: string; decimals?: number }> {
  const [symbol, decimals] = await Promise.all([
    client.readContract({ address, abi: tokenAbi, functionName: "symbol" }).catch(() => undefined),
    client.readContract({ address, abi: tokenAbi, functionName: "decimals" }).catch(() => undefined),
  ]);
  return { ...(symbol !== undefined && /^[\p{L}\p{N}.\-]{1,16}$/u.test(symbol) ? { symbol } : {}), ...(decimals === undefined ? {} : { decimals }) };
}

/** Throws when Base holds no such job, or none BrainChain has decided; anything else is a check. */
export async function verifyJob(ctx: Context, base: PublicClient, id: bigint): Promise<JobReport> {
  const [job, hold, judgment, bar] = await Promise.all([
    base.readContract({ address: JOBS, abi: jobsAbi, functionName: "getJob", args: [id] }),
    base.readContract({ address: APPEAL_HOOK, abi: hookAbi, functionName: "holdOf", args: [id] }),
    base.readContract({ address: EVALUATOR, abi: evaluatorAbi, functionName: "judgmentOf", args: [JOBS, id] }),
    base.readContract({ address: EVALUATOR, abi: evaluatorAbi, functionName: "minConfidenceBps" }),
  ]);
  // The job contract answers an id it never issued with an empty job.
  if (isAddressEqual(job.client, zeroAddress)) throw new Error(`The job contract ${JOBS} on Base holds no job ${id}`);
  if (!isAddressEqual(job.evaluator, EVALUATOR)) throw new Error(`Job ${id} names the evaluator ${job.evaluator}, not BrainChain's ${EVALUATOR}, so BrainChain does not decide it`);
  const status = JOB_STATUS[job.status];
  if (!status) throw new Error(`Job ${id} has status ${job.status}, which this version does not know`);
  if (!judgment.decided) throw new Error(`BrainChain has made no decision on job ${id}, which is ${status}`);

  const token = await tokenOf(base, job.paymentToken);
  const amount = (units: bigint) => `${token.decimals === undefined ? `${units} units` : formatUnits(units, token.decimals)} ${token.symbol ?? `of ${short(job.paymentToken)}`}`;
  const report: JobReport = {
    job: {
      id: id.toString(),
      contract: JOBS,
      status,
      client: job.client,
      provider: job.provider,
      budget: job.budget.toString(),
      token: job.paymentToken,
      ...token,
      deliverable: hold.deliverable,
    },
    checks: [],
    decisions: [],
  };
  const add = (name: string, state: Check["status"], message: string) => void report.checks.push({ name, status: state, message: clean(message) });
  const check = (name: string, pass: boolean, ok: string, otherwise: string) => add(name, pass ? "ok" : "fail", pass ? ok : otherwise);
  add("job", "ok", `job ${id} on ${short(JOBS)} names BrainChain's evaluator ${short(EVALUATOR)}: ${amount(job.budget)} from ${short(job.client)} for ${short(job.provider)}'s work, now ${status}`);

  /** The log entry the evaluator was handed: the one whose fields, signed for this job, give the digest Base holds. */
  async function applied(decisionId: bigint, appeal: boolean, digest: Hex) {
    for (const set of ctx.network.sets) {
      const log = { address: set.log, abi: decisionLogAbi } as const;
      if (decisionId > (await ctx.client.readContract({ ...log, functionName: "count" }))) continue;
      const { answer, confidenceBps, recordedAt } = await ctx.client.readContract({ ...log, functionName: "get", args: [decisionId] });
      const accept = answer === YES;
      const message = { jobContract: JOBS, jobId: id, deliverable: hold.deliverable, appeal, accept, confidenceBps, logChainId: BigInt(ctx.network.chainId), decisionLog: set.log, decisionId } as const;
      if (hashTypedData({ domain: DOMAIN, types: DECISION_TYPES, primaryType: "Decision", message }) === digest) return { id: decisionId, set, accept, confidenceBps, recordedAt };
    }
    return undefined;
  }
  type Applied = NonNullable<Awaited<ReturnType<typeof applied>>>;
  const says = (d: Applied, what: string) =>
    `the ${what} applied on Base is BrainChain's decision ${d.id} in set ${d.set.key}: ${d.accept ? "accept" : "reject"} at ${percent(d.confidenceBps)}, about this job and the deliverable its provider submitted`;
  const unlike = (decisionId: bigint, what: string) => `the ${what} applied on Base names BrainChain's decision ${decisionId}, but no DecisionLog holds that decision with the answer and confidence that were signed for this job`;

  async function decision(d: Applied, role: "first decision" | "ruling", appeal?: JobAppeal): Promise<void> {
    const on = { ...ctx, set: d.set as ContractSet };
    const checked = await verifyDecision(on, d.id, undefined, { brief: job.description, deliverable: hold.deliverable, ...(appeal ? { appeal } : {}) }).catch(
      (error: unknown): DecisionReport => ({ id: Number(d.id), checks: [{ name: "rpc", status: "error", message: `could not check decision ${d.id}: ${errorMessage(error)}` }] }),
    );
    report.decisions.push({ ...checked, set: d.set.key, role });
  }

  const first = await applied(judgment.decisionId, false, judgment.digest);
  if (!first) {
    add("decision", "fail", unlike(judgment.decisionId, "first decision"));
    return report;
  }
  add("decision", "ok", says(first, "first decision"));
  const fault = await brainFault(ctx, { chainId: ctx.network.chainId, decisionLog: first.set.log, brain: judgment.signer, at: Number(first.recordedAt) });
  check("signer", fault === undefined, `it was signed by ${short(judgment.signer)}, the brain of that DecisionLog when it recorded the decision`, `it was signed by ${judgment.signer}, but ${fault}`);
  const completes = first.accept && first.confidenceBps >= bar;
  const rule = `${first.accept ? "accept" : "reject"} at ${percent(first.confidenceBps)}, with a bar of ${percent(bar)}, ${does(completes)}`;
  check("outcome", judgment.completes === completes, `${rule}, as the evaluator applied it`, `${rule}, but the evaluator holds that it ${does(judgment.completes)}`);
  await decision(first, "first decision");

  const appealed = !isAddressEqual(hold.appellant, zeroAddress);
  const appellant = judgment.completes ? "client" : "provider";
  if (status === "submitted") {
    const [from, period] = appealed ? [hold.appealedAt, hold.rulingPeriod] : [hold.decidedAt, hold.window];
    const ends = utc(from + BigInt(period));
    add("settled", "skip", `settled: not yet. ${appealed ? `The ${appellant} appealed, and the ruling is due by ${ends}` : `The ${appellant} can appeal until ${ends}, and after that anyone can settle the job`}`);
    return report;
  }
  if (status === "expired") {
    add("settled", "skip", "settled: the job expired before the decision settled it, which refunds the client whatever was decided");
    return report;
  }

  let hash: Hex | undefined;
  let receipt: TransactionReceipt;
  try {
    hash = await settlement(base, id, hold.decidedAt);
    if (!hash) throw new Error("no Settled event of the evaluator names it");
    receipt = await base.getTransactionReceipt({ hash });
  } catch (error) {
    add("settled", "error", `the job is ${status}, but the transaction that settled it could not be read: ${errorMessage(error)}`);
    return report;
  }
  report.job.settledIn = hash;
  const at = <T extends { address: Address }>(address: Address, logs: T[]) => logs.filter((log) => isAddressEqual(log.address, address));
  const ours = <T extends { args: { jobId: bigint } }>(logs: T[]) => logs.filter((log) => log.args.jobId === id);
  const byEvaluator = ours(at(EVALUATOR, parseEventLogs({ abi: evaluatorAbi, logs: receipt.logs })).filter((log) => isAddressEqual(log.args.jobContract, JOBS)));
  const byJobs = ours(at(JOBS, parseEventLogs({ abi: jobsAbi, logs: receipt.logs })));
  const byHook = ours(at(APPEAL_HOOK, parseEventLogs({ abi: hookAbi, logs: receipt.logs })));
  const moved = at(job.paymentToken, parseEventLogs({ abi: tokenAbi, logs: receipt.logs }));
  const sent = (from: Address, to: Address, value: bigint) => moved.some(({ args }) => isAddressEqual(args.from, from) && isAddressEqual(args.to, to) && args.value === value);

  const settled = byEvaluator.find((log) => log.eventName === "Settled");
  const ended = byJobs.find((log) => log.eventName === "JobCompleted" || log.eventName === "JobRejected");
  if (settled?.eventName !== "Settled" || !ended || !("reason" in ended.args)) {
    add("settled", "fail", `transaction ${hash} does not settle job ${id} on both the evaluator and the job contract`);
    return report;
  }
  const { reason } = ended.args;
  const ruled = byEvaluator.some((log) => log.eventName === "Decided" && log.args.appeal);
  let last = first;
  let expected = judgment.completes;
  let confirmed = false;
  if (ruled) {
    const ruling = await applied(settled.args.decisionId, true, reason);
    if (!ruling) {
      add("ruling", "fail", unlike(settled.args.decisionId, "ruling"));
      return report;
    }
    const confident = ruling.confidenceBps >= bar;
    expected = confident ? ruling.accept : judgment.completes;
    confirmed = confident && ruling.accept === judgment.completes;
    last = ruling;
    add("ruling", "ok", `${says(ruling, `ruling on the ${appellant}'s appeal`)}${confident ? "" : `. That is under the bar of ${percent(bar)}, so the first decision stands`}`);
    await decision(ruling, "ruling", { appellant, outcome: judgment.completes ? "complete" : "reject", decision: first.id.toString() });
  }
  const completed = ended.eventName === "JobCompleted";
  const agrees = completed === expected && settled.args.completed === expected && (status === "completed") === expected && settled.args.decisionId === last.id && (ruled || reason === judgment.digest);
  check(
    "settled",
    agrees,
    `decision ${last.id} settled the job in ${short(hash)}, block ${receipt.blockNumber}: it ${does(expected)}, and the job contract keeps the decision's digest as its reason`,
    `decision ${last.id} ${does(expected)}, but transaction ${hash} settled it on decision ${settled.args.decisionId} as ${completed ? "completed" : "rejected"}`,
  );

  const released = byJobs.flatMap((log) => (log.eventName === "PaymentReleased" ? [{ to: log.args.recipient, value: log.args.amount }] : []));
  const refunded = byJobs.flatMap((log) => (log.eventName === "Refunded" ? [{ to: log.args.client, value: log.args.amount }] : []));
  const [mine, others] = completed ? [released, refunded] : [refunded, released];
  const due = completed ? [job.provider, job.payoutReceiver] : [job.client];
  const arrived = mine.every(({ to, value }) => due.some((address) => isAddressEqual(address, to)) && sent(JOBS, to, value));
  const nothingLeft = job.budget === job.settledAmount;
  check(
    "paid",
    others.length === 0 && arrived && (mine.length > 0 || nothingLeft),
    mine.length > 0 ? mine.map(({ to, value }) => `${amount(value)} went from the job contract to ${completed ? "the provider's side" : "the client"}, ${short(to)}`).join(", and ") : "nothing was left in the job contract to pay",
    `the job was ${completed ? "completed" : "rejected"}, but transaction ${hash} does not show its money going to the ${completed ? "provider" : "client"} alone`,
  );
  if (appealed) {
    const back = getAddress(hold.appellant);
    const to = !confirmed ? back : isAddressEqual(back, job.client) ? job.provider : job.client;
    const bond = byHook.find((log) => log.eventName === "BondSettled");
    check(
      "bond",
      bond?.eventName === "BondSettled" && isAddressEqual(bond.args.to, to) && bond.args.bond === hold.bond && sent(APPEAL_HOOK, to, hold.bond),
      `the appeal's bond of ${amount(hold.bond)} went ${confirmed ? `to the side that won, ${short(to)}, because the ruling confirmed the first decision` : `back to the ${appellant}, ${short(to)}`}`,
      `the appeal's bond of ${amount(hold.bond)} is due to ${to}, and transaction ${hash} does not send it there`,
    );
  }
  return report;
}

/** The transaction that settled a job, searched forward from its first decision. */
async function settlement(base: PublicClient, jobId: bigint, decidedAt: bigint): Promise<Hex | undefined> {
  const head = await base.getBlock();
  let from = await blockAt(base, head, decidedAt);
  let span = LOG_SPAN;
  while (from <= head.number) {
    const to = from + span - 1n < head.number ? from + span - 1n : head.number;
    let logs;
    try {
      logs = await base.getLogs({ address: EVALUATOR, event: evaluatorAbi[3], args: { jobContract: JOBS, jobId }, fromBlock: from, toBlock: to, strict: true });
    } catch (error) {
      if (span <= MIN_LOG_SPAN) throw error;
      span /= 10n;
      continue;
    }
    if (logs[0]) return logs[0].transactionHash;
    from = to + 1n;
  }
  return undefined;
}

/** A block no later than `time` and close to it. Base makes one every two seconds, so the first step lands there. */
async function blockAt(base: PublicClient, head: { number: bigint; timestamp: bigint }, time: bigint): Promise<bigint> {
  let { number, timestamp } = head;
  while (timestamp > time && number > 0n) {
    const back = (timestamp - time + BLOCK_SECONDS - 1n) / BLOCK_SECONDS;
    number = number > back ? number - back : 0n;
    ({ timestamp } = await base.getBlock({ blockNumber: number }));
  }
  return number;
}
