// A decision replayed: the request a judge beside Jev was sent, rebuilt from the record that commits to it, sent again
// to any OpenAI-compatible model, and each answer read as the brain reads a judge's and set beside the record's.
// A judge answered once, sampled by its host, so a replay shows how another answer compares and whether it would have
// moved the decision. It cannot show that the recorded answer was the judge's.

import { taskBoardAbi } from "./abi.js";
import { bodyHash, judgeBodies, optionsOf, parseOpinion, type Question } from "./judge.js";
import { isRule, merges, panelRules, weightedRule } from "./panel.js";
import { askedState, clean, errorMessage, examineDecision, outcomeOf, type Check, type Context, type DecisionRecord, type Examined, type Outcome } from "./verify.js";

/** Where a decision is replayed, and how often. */
export interface ReplayTarget {
  /** The API's base URL, to which `/chat/completions` is added, such as https://api.openai.com/v1. */
  baseUrl: string;
  model: string;
  /** Sent as a bearer token. None for a model that takes no key. */
  apiKey?: string;
  /** 1 when absent; at most MAX_RUNS. */
  runs?: number;
  /** For each run; a judge's own 120 seconds when absent. */
  timeoutMs?: number;
  /** The recorded judge, by model, whose request is sent and whose place the answers take; the first judge asked when absent. */
  judge?: string;
  fetch?: typeof fetch;
}

/** A member of the panel that answered, as the record keeps it. */
export interface Member {
  /** `Jev`, `the second grader` or `the judge <model>`. */
  role: string;
  model: string;
  probabilities: Record<string, number>;
  /** Its probability of paying, measured as Jev's is. */
  paid: number;
}

/** A decision under the record's rule, and what the chain does with it at the record's threshold. */
export interface Settled {
  /** The probability of paying under the record's rule. */
  paying: number;
  answer: string;
  confidence: number;
  outcome: string;
}

export interface ReplayRun {
  run: number;
  /** `off-schema` is a reply the brain could not read probabilities from, which it would have asked again for. */
  status: "answered" | "off-schema" | "failed" | "timed out";
  ms: number;
  probabilities?: Record<string, number>;
  /** The option it puts most on. */
  top?: { option: string; probability: number };
  paid?: number;
  /** Its probability of paying less each recorded member's, in panel order. */
  differences?: { model: string; difference: number }[];
  /** The decision with this answer in the replaced judge's place. Absent where the record leaves the panel's order open and the orders it allows disagree. */
  decision?: Settled & { changed: boolean };
  /** An off-schema reply's message, cut short. */
  content?: string;
  error?: string;
}

export interface ReplayReport {
  id: number;
  kind?: string;
  task?: number;
  title?: string;
  outside?: boolean;
  /** brainchain-verify's verdict on the decision, and its checks. */
  verdict: Outcome;
  checks: Check[];
  /** Why the decision cannot be replayed. Nothing was sent. */
  refused?: string;
  request?: {
    /** The recorded judge whose request was rebuilt. */
    model: string;
    role: string;
    /** The request hash the record names, which the rebuilt request has. */
    requestHash: string;
    maxTokens: number;
    maxReasoningTokens?: number;
    /** The hash of what was sent: the same request, naming the model replayed. The recorded one when that is the judge's model. */
    sentHash: string;
  };
  /** The endpoint, without its query, and the model asked. */
  target?: { url: string; model: string; runs: number; timeoutMs: number };
  recorded?: {
    rule: string;
    weights?: number[];
    /** A panel short of a member pays only from this. */
    bar?: number;
    threshold: { bps: number; name: string };
    members: Member[];
    /** The replaced judge's weight under the weighted rule. */
    weight?: number;
    /** Absent where the record leaves the panel's order open and the orders it allows disagree. */
    decision?: Settled;
  };
  runs: ReplayRun[];
}

export const MAX_RUNS = 20;
/** A judge's timeout in the brain (JUDGE_TIMEOUT_MS). */
export const REPLAY_TIMEOUT_MS = 120_000;
const MAX_REPLY_BYTES = 1024 * 1024;
const MAX_CONTENT = 300;
const PRIVATE = "[private]";
const YES = new Set(["accept", "pay"]);

/** Fetches and verifies decision `id` as verifyDecision does, rebuilds a judge's request from its record, sends it to `target` and reads each answer as the brain does. */
export async function replayDecision(ctx: Context, id: bigint, target: ReplayTarget): Promise<ReplayReport> {
  const examined = await examineDecision(ctx, id);
  const { report: r } = examined;
  const report: ReplayReport = {
    id: r.id,
    ...(r.kind ? { kind: r.kind } : {}),
    ...(r.task !== undefined ? { task: r.task } : {}),
    ...(r.title ? { title: r.title } : {}),
    ...(r.outside ? { outside: true } : {}),
    verdict: outcomeOf([r]),
    checks: r.checks,
    runs: [],
  };
  const plan = planOf(examined, target.judge);
  if ("refused" in plan) return { ...report, refused: plan.refused };

  const { judge, members, seat, question, state, at, rule } = plan;
  const record = examined.record!;
  const sent = judgeBodies(target.model, question, state, judge.maxReasoningTokens)[at]!;
  const runs = Math.min(Math.max(1, Math.trunc(target.runs ?? 1)), MAX_RUNS);
  const timeoutMs = target.timeoutMs ?? REPLAY_TIMEOUT_MS;
  const url = new URL(target.baseUrl);
  url.pathname = `${url.pathname.replace(/\/+$/, "")}/chat/completions`;
  const threshold = await thresholdOf(ctx, examined, rule.ruling);
  const recorded = settle(record, rule, members, threshold, members);

  report.request = {
    model: clean(judge.model),
    role: judge.role,
    requestHash: judge.requestHash,
    maxTokens: at === 0 ? 8000 : 2000,
    ...(judge.maxReasoningTokens !== undefined ? { maxReasoningTokens: judge.maxReasoningTokens } : {}),
    sentHash: bodyHash(sent),
  };
  report.target = { url: `${url.origin}${url.pathname}`, model: target.model, runs, timeoutMs };
  report.recorded = {
    rule: rule.name,
    ...(rule.weights ? { weights: rule.weights } : {}),
    ...(rule.bar !== undefined ? { bar: rule.bar } : {}),
    threshold,
    members: answered(members),
    ...(rule.name === "weighted" && rule.weights && members.length === 1 ? { weight: rule.weights[seat] } : {}),
    ...(recorded ? { decision: recorded } : {}),
  };

  const scrub = (text: string): string => (target.apiKey ? text.replaceAll(target.apiKey, "[key]") : text);
  for (let run = 1; run <= runs; run++) {
    const asked = await ask(target, url, sent, question, timeoutMs, scrub);
    if (asked.status !== "answered") {
      report.runs.push({ run, ...asked });
      continue;
    }
    const probabilities = asked.probabilities!;
    const paid = rule.paidOf(probabilities);
    const stand = members.map((order) => order.map((m) => (m === judge ? { ...judge, model: target.model, probabilities, paid } : m)));
    const decision = recorded && settle(record, rule, stand, threshold, members);
    report.runs.push({
      run,
      ...asked,
      top: topOf(question, probabilities),
      paid,
      differences: answered(members).map((m) => ({ model: m.model, difference: round(paid - m.paid) })),
      ...(decision ? { decision: { ...decision, changed: decision.outcome !== recorded!.outcome } } : {}),
    });
  }
  return report;
}

interface Seated extends Member {
  requestHash: string;
  maxReasoningTokens?: number;
}

/** The panel in its order, Jev first, with each member the panel went without left empty. Each order the record allows, when it leaves later judges' places open. */
type Orders = (Seated | undefined)[][];

type Plan = { judge: Seated; members: Orders; seat: number; question: Question; state: string; at: number; rule: Rule } | { refused: string };

const isPrivate = (record: DecisionRecord, state: Record<string, unknown> | undefined): boolean => {
  const task = state?.task as { brief?: unknown } | undefined;
  const criteria = record.request.questions.decision.criteria;
  return Object.hasOwn(record, "private") || state?.result === PRIVATE || task?.brief === PRIVATE || (Array.isArray(criteria) && criteria.includes(PRIVATE));
};

/** What a replay sends and where its answers sit, or why the record allows none. */
function planOf({ report, record }: Examined, wanted: string | undefined): Plan {
  if (!record) return { refused: "its record could not be read as a decision record, so there is no request to rebuild; the checks say why" };
  let parsed: Record<string, unknown> | undefined;
  try {
    parsed = JSON.parse(record.request.state) as Record<string, unknown>;
  } catch {
    parsed = undefined;
  }
  if (isPrivate(record, parsed)) return { refused: "it is about a private task. Its brief and result open only to the agent that paid, the worker hired and the judges, so the public record holds no request that can be sent again" };
  if (report.withheld) return { refused: "its record is served without the work, which stays private until the work is accepted, so the state the judges read cannot be rebuilt" };
  const unmatched = report.checks.find((c) => (c.name === "record-hash" || c.name === "input-hash") && c.status !== "ok");
  if (unmatched) return { refused: `its record is not the one the chain committed to: ${unmatched.message}` };
  if (report.kind !== "grade" && report.kind !== "ruling") return { refused: `it is a ${report.kind ?? "decision of an unknown kind"}. Only grades and rulings are put to judges beside Jev, so its record names no judge's request` };
  if (record.oracle !== undefined) return { refused: "an external check decided it by rule, and no judge was asked" };

  const question = record.request.questions.decision;
  const rule = rulingOf(record);
  if (typeof rule === "string") return { refused: rule };
  const members = seatsOf(record, rule.paidOf);
  if (typeof members === "string") return { refused: members };
  const judges = members[0]!.flatMap((m, i) => (m && i > 0 ? [[m, i] as const] : []));
  if (judges.length === 0) return { refused: "Jev decided it alone, before judges were asked beside it, so its record names no judge's request" };
  const chosen = wanted === undefined ? judges[0] : judges.find(([m]) => m.model === wanted);
  if (!chosen) return { refused: `its record holds no judge ${clean(wanted!)}. The judges that answered are ${judges.map(([m]) => clean(m.model)).join(" and ")}` };
  const [judge, seat] = chosen;

  const asked = askedState(record.request.state);
  if ("fingerprints" in asked) return { refused: "the judges read page text the record keeps only as fingerprints, so the state they were sent cannot be rebuilt from it" };
  const at = judgeBodies(judge.model, question, asked.state, judge.maxReasoningTokens).findIndex((body) => bodyHash(body) === judge.requestHash);
  if (at < 0) return { refused: `the request its record names for ${judge.role}, ${clean(String(judge.requestHash))}, is not its question and state as the brain puts them to a judge, so it cannot be rebuilt` };
  return { judge, members, seat, question, state: asked.state, at, rule };
}

interface Rule {
  name: string;
  weights?: number[];
  bar?: number;
  ruling: boolean;
  yes: string;
  no: string;
  paidOf: (probabilities: Record<string, number>) => number;
}

const share = (parts: number[]): number => Math.min(1, Number(parts.reduce((sum, p) => sum + p, 0).toFixed(4)));
const round = (value: number): number => Number(value.toFixed(4));
const isNumber = (value: unknown): value is number => typeof value === "number" && Number.isFinite(value);

/** The rule the record states: the panel's, with its weights and a degraded panel's bar, or the two graders' lower-of before panels. A string says why there is none. */
function rulingOf(record: DecisionRecord): Rule | string {
  const panel = record.panel as { rule?: unknown; weights?: unknown; degraded?: { bar?: unknown } } | undefined;
  const ruling = record.kind === "ruling";
  const levels = record.request.questions.decision.criteria;
  const { passFrom } = record;
  const paidKeys = Array.isArray(levels) && typeof passFrom === "number" && Number.isInteger(passFrom) && passFrom >= 1 && passFrom < levels.length ? levels.map((_, i) => String(i)).slice(passFrom) : undefined;
  if (!ruling && !paidKeys) return "its record does not name a pass level among its levels, so no answer's probability of paying can be measured as the brain measured it";
  const weights = Array.isArray(panel?.weights) && panel.weights.every(isNumber) ? panel.weights : undefined;
  return {
    name: typeof panel?.rule === "string" ? panel.rule : "lower-of",
    ...(weights ? { weights } : {}),
    ...(isNumber(panel?.degraded?.bar) ? { bar: panel.degraded.bar } : {}),
    ruling,
    yes: ruling ? "pay" : "accept",
    no: ruling ? "refund" : "reject",
    paidOf: ruling ? (p) => p.pay ?? 0 : (p) => share(paidKeys!.map((key) => p[key] ?? 0)),
  };
}

const isJudge = (value: unknown): value is { model: string; probabilities: Record<string, number>; paid: number; requestHash: string; maxReasoningTokens?: number } => {
  const j = value as Record<string, unknown> | null;
  return typeof j === "object" && j !== null && typeof j.model === "string" && typeof j.probabilities === "object" && j.probabilities !== null && isNumber(j.paid) && typeof j.requestHash === "string";
};

/**
 * Every order the record allows its panel, as verify's panel check reads it: Jev, then the second grader, then the
 * judges after it, with a gap for each member the panel went without. A judge after the second that the panel went
 * without leaves the places of the later judges that answered open, so each merge is an order it allows.
 */
function seatsOf(record: DecisionRecord, paidOf: Rule["paidOf"]): Orders | string {
  const panel = record.panel as { judges?: unknown; degraded?: { missing?: unknown } } | undefined;
  const later = Array.isArray(panel?.judges) ? panel.judges : [];
  if (![record.second, ...later].every((j) => j === undefined || isJudge(j))) return "its record keeps a judge without the model, probabilities and request hash the brain records";
  const seated = (j: unknown, role: string): Seated => {
    const { model, probabilities, paid, requestHash, maxReasoningTokens } = j as Seated;
    return { role, model, probabilities, paid, requestHash, ...(maxReasoningTokens !== undefined ? { maxReasoningTokens } : {}) };
  };
  const jevAnswered = Object.keys(record.probabilities).length > 0;
  const jev: Seated | undefined = jevAnswered
    ? { role: "Jev", model: typeof record.model === "string" ? record.model : "Jev", probabilities: record.probabilities, paid: isNumber(record.jevPaid) ? record.jevPaid : paidOf(record.probabilities), requestHash: "" }
    : undefined;
  const second = record.second === undefined ? undefined : seated(record.second, "the second grader");
  const after = later.map((j) => seated(j, `the judge ${clean((j as Seated).model)}`));
  const missing = Array.isArray(panel?.degraded?.missing) ? panel.degraded.missing.length : 0;
  const gone = missing - (jevAnswered ? 0 : 1);
  const head = [jev, ...(second ? [second] : gone > 0 ? [undefined] : [])];
  const open = second || gone === 0 ? gone : gone - 1;
  return merges<Seated | undefined>(after, Array<undefined>(Math.max(0, open)).fill(undefined)).map((rest) => [...head, ...rest]);
}

const answered = (orders: Orders): Member[] => orders[0]!.flatMap((m) => (m ? [{ role: m.role, model: clean(m.model), probabilities: m.probabilities, paid: m.paid }] : []));

/**
 * The decision under the record's rule from the members in `orders`, at the record's threshold. Under the weighted
 * rule, only the orders under which the recorded members give the record's own weighted value count; undefined when
 * those disagree here.
 */
function settle(record: DecisionRecord, rule: Rule, orders: Orders, threshold: { bps: number; appeal?: boolean }, recorded: Orders): Settled | undefined {
  const values = new Set<number>();
  const written = (record.panel as { rules?: Record<string, unknown> } | undefined)?.rules?.weighted;
  const { name, weights } = rule;
  if (!isRule(name) || (name === "weighted" && !weights)) return undefined;
  orders.forEach((order, i) => {
    const paid = order.map((m) => m?.paid);
    if (name !== "weighted") {
      if (paid.some(isNumber)) values.add(panelRules(paid.filter(isNumber))[name]);
      return;
    }
    const mine = weightedRule(weights!, recorded[i]!.map((m) => m?.paid));
    if (orders.length > 1 && isNumber(written) && mine !== undefined && Math.abs(mine - written) > 1e-6) return;
    const value = weightedRule(weights!, paid);
    if (value !== undefined) values.add(value);
  });
  if (values.size !== 1) return undefined;
  let [paying] = values as unknown as [number];
  if ([record.checks, record.shape, record.key, record.quotes].includes("failed")) paying = 0;
  const yes = paying >= (rule.bar ?? 0.5);
  const confidence = round(yes ? paying : 1 - paying);
  const bps = Math.round(confidence * 10_000);
  const outcome = rule.ruling
    ? bps >= threshold.bps
      ? yes
        ? "the model is paid"
        : "the poster is refunded"
      : threshold.appeal
        ? "the ruling under appeal stands"
        : "the grade stands"
    : yes && bps >= threshold.bps
      ? "the work is accepted"
      : "the work is not accepted";
  return { paying, answer: yes ? rule.yes : rule.no, confidence, outcome };
}

/** The threshold the chain held this decision to: the task's, or for work delivered outside BrainChain, the board's grade bar when it was recorded. */
async function thresholdOf({ client, set }: Context, { report, task, block }: Examined, ruling: boolean): Promise<{ bps: number; name: string; appeal?: boolean }> {
  if (task !== undefined) {
    const terms = await client.readContract({ address: set.board, abi: taskBoardAbi, functionName: "get", args: [task] });
    if (!ruling) return { bps: terms.gradeThresholdBps, name: `task ${task}'s grade threshold` };
    const [appeal] = await client.getContractEvents({ address: set.board, abi: taskBoardAbi, eventName: "AppealRuled", args: { id: task, decisionId: BigInt(report.id) }, fromBlock: BigInt(set.fromBlock), strict: true });
    return { bps: terms.ruleThresholdBps, name: `task ${task}'s ruling threshold`, ...(appeal ? { appeal: true } : {}) };
  }
  const config = await client
    .readContract({ address: set.board, abi: taskBoardAbi, functionName: "config", blockNumber: block })
    .catch(() => client.readContract({ address: set.board, abi: taskBoardAbi, functionName: "config" }));
  return { bps: config[1], name: "the board's grade bar" };
}

function topOf(question: Question, probabilities: Record<string, number>): { option: string; probability: number } {
  const [option] = optionsOf(question).reduce<[string, number]>((best, o) => ((probabilities[o] ?? 0) > best[1] ? [o, probabilities[o]!] : best), ["", -1]);
  return { option, probability: probabilities[option]! };
}

const excerpt = (text: string): string => {
  const chars = [...clean(text)];
  return chars.length > MAX_CONTENT ? `${chars.slice(0, MAX_CONTENT - 1).join("")}…` : chars.join("");
};

/** A reply's body, cut off where it outgrows MAX_REPLY_BYTES. */
async function bodyOf(response: Response): Promise<{ text: string; whole: boolean }> {
  if (!response.body) return { text: "", whole: true };
  const chunks: Uint8Array[] = [];
  let size = 0;
  for await (const chunk of response.body as AsyncIterable<Uint8Array>) {
    chunks.push(chunk);
    size += chunk.length;
    if (size > MAX_REPLY_BYTES) {
      await response.body.cancel().catch(() => {});
      return { text: Buffer.concat(chunks).subarray(0, MAX_REPLY_BYTES).toString("utf8"), whole: false };
    }
  }
  return { text: Buffer.concat(chunks).toString("utf8"), whole: true };
}

/** One run: the request sent as the brain sends a judge's, and the reply read as its askOpinion reads one. */
async function ask(target: ReplayTarget, url: URL, body: string, question: Question, timeoutMs: number, scrub: (text: string) => string): Promise<Omit<ReplayRun, "run">> {
  const started = Date.now();
  const ms = () => Date.now() - started;
  try {
    const response = await (target.fetch ?? fetch)(url, {
      method: "POST",
      headers: { "content-type": "application/json", ...(target.apiKey ? { authorization: `Bearer ${target.apiKey}` } : {}) },
      body,
      redirect: "error",
      signal: AbortSignal.timeout(timeoutMs),
    });
    const { text, whole } = await bodyOf(response);
    if (!response.ok) return { status: "failed", ms: ms(), error: scrub(`the endpoint answered ${response.status}${text.trim() ? `: ${excerpt(text.trim())}` : ""}`) };
    if (!whole) return { status: "failed", ms: ms(), error: `the reply is larger than ${MAX_REPLY_BYTES / 1024 / 1024} MB` };
    let reply: { choices?: { message?: { content?: unknown } }[] } | null;
    try {
      reply = JSON.parse(text) as typeof reply;
    } catch {
      return { status: "failed", ms: ms(), error: scrub(`the reply is not JSON: ${excerpt(text)}`) };
    }
    const content = reply?.choices?.[0]?.message?.content;
    const probabilities = typeof content === "string" ? parseOpinion(question, content) : undefined;
    if (!probabilities) return { status: "off-schema", ms: ms(), content: scrub(typeof content === "string" ? excerpt(content) : ""), ...(typeof content === "string" ? {} : { error: "the reply holds no message" }) };
    return { status: "answered", ms: ms(), probabilities };
  } catch (error) {
    if (error instanceof Error && error.name === "TimeoutError") return { status: "timed out", ms: ms(), error: `no answer within ${timeoutMs / 1000} s` };
    return { status: "failed", ms: ms(), error: scrub(errorMessage(error)) };
  }
}
