// A payment held in escrow until BrainChain decides on the work, held to the decision it was released or returned on.

import {
  decodeFunctionData,
  encodeAbiParameters,
  formatUnits,
  isAddressEqual,
  keccak256,
  parseAbi,
  parseAbiParameters,
  parseEventLogs,
  recoverTypedDataAddress,
  slice,
  toFunctionSelector,
  toHex,
  TransactionReceiptNotFoundError,
  type Address,
  type Hex,
  type PublicClient,
  type TypedData,
} from "viem";

import { decisionLogAbi, taskBoardAbi } from "./abi.js";
import { tokenOf } from "./jobs.js";
import { brainNamedBy, clean, errorMessage, verifyDecision, type Check, type Context, type DecisionReport } from "./verify.js";

/** commerce-payments v1.1.0's AuthCaptureEscrow, at one address on every chain it is on. */
export const ESCROW: Address = "0xf96815976523E00e65Be8f34cA5e64b4f41EB19c";

/** A chain BrainChain's escrow payments are held on, with BrainChain's contracts there once they are deployed. */
export interface PaymentChain {
  name: string;
  chainId: number;
  client: PublicClient;
  contracts: readonly Address[];
}

export const PAYMENT_CHAINS: readonly Omit<PaymentChain, "client">[] = [
  { name: "Base", chainId: 8453, contracts: [] },
  { name: "Robinhood Chain", chainId: 4663, contracts: [] },
];

const YES: Hex = `0x${"0".repeat(63)}1`;
/** DecisionLog.Kind: the two that judge work. */
const GRADE = 2;
const RULING = 3;

const PAYMENT_INFO =
  "(address operator, address payer, address receiver, address token, uint120 maxAmount, uint48 preApprovalExpiry, uint48 authorizationExpiry, uint48 refundExpiry, uint16 minFeeBps, uint16 maxFeeBps, address feeReceiver, uint256 salt)";
const DECISION = "(bytes24 task, bytes32 paymentInfoHash, bool accepted, bool isFinal, uint16 confidenceBps, uint256 decisionId, address decisionLog)";
const STAGE_DECISION = "(bytes24 task, bytes32 paymentInfoHash, uint8 stage, bool accepted, bool isFinal, uint16 confidenceBps, uint256 decisionId, address decisionLog)";
const STAGE = "(bytes24 task, uint48 windowsClose, uint120 amount)";

const judgedEvents = parseAbi([
  "event Captured(bytes32 indexed paymentInfoHash, bytes24 indexed task, uint256 indexed decisionId, address decisionLog, uint256 amount, uint256 fee)",
  "event Voided(bytes32 indexed paymentInfoHash, bytes24 indexed task, uint256 indexed decisionId, address decisionLog)",
]);
const stagedEvents = parseAbi([
  "event Captured(bytes32 indexed paymentInfoHash, bytes24 indexed task, uint256 indexed decisionId, uint8 stage, address decisionLog, uint256 amount, uint256 fee)",
  "event Refused(bytes32 indexed paymentInfoHash, bytes24 indexed task, uint256 indexed decisionId, uint8 stage, address decisionLog, uint256 amount)",
  "event Voided(bytes32 indexed paymentInfoHash, uint256 amount)",
]);
const callsAbi = parseAbi([
  `function capture(${PAYMENT_INFO} paymentInfo, ${DECISION} decision, bytes signature)`,
  `function void(${PAYMENT_INFO} paymentInfo, ${DECISION} decision, bytes signature)`,
  `function capture(${PAYMENT_INFO} paymentInfo, ${STAGE_DECISION} decision, bytes signature)`,
  `function refuse(${PAYMENT_INFO} paymentInfo, ${STAGE_DECISION} decision, bytes signature)`,
]);
const contractAbi = parseAbi([
  "function brainOf(bytes32 paymentInfoHash) view returns (address)",
  "function settled(bytes32 paymentInfoHash) view returns (uint256)",
  `function planOf(uint256 salt) view returns (uint16 barBps, ${STAGE}[] stages)`,
]);
const escrowAbi = parseAbi([
  "function getTokenStore(address operator) view returns (address)",
  "function paymentState(bytes32 paymentInfoHash) view returns (bool hasCollectedPayment, uint120 capturableAmount, uint120 refundableAmount)",
  "event PaymentCaptured(bytes32 indexed paymentInfoHash, uint256 amount, uint256 feeAmount, address feeReceiver)",
  "event PaymentVoided(bytes32 indexed paymentInfoHash, uint256 amount)",
  "event PaymentReclaimed(bytes32 indexed paymentInfoHash, uint256 amount)",
]);
const transferAbi = parseAbi(["event Transfer(address indexed from, address indexed to, uint256 value)"]);

const PAYMENT_INFO_TYPEHASH = keccak256(
  toHex(
    "PaymentInfo(address operator,address payer,address receiver,address token,uint120 maxAmount,uint48 preApprovalExpiry,uint48 authorizationExpiry,uint48 refundExpiry,uint16 minFeeBps,uint16 maxFeeBps,address feeReceiver,uint256 salt)",
  ),
);
const infoTuple = parseAbiParameters(PAYMENT_INFO);
const planTuple = parseAbiParameters(`uint16 barBps, ${STAGE}[] stages`);

const DECISION_FIELDS = [
  { name: "task", type: "bytes24" },
  { name: "paymentInfoHash", type: "bytes32" },
  { name: "accepted", type: "bool" },
  { name: "isFinal", type: "bool" },
  { name: "confidenceBps", type: "uint16" },
  { name: "decisionId", type: "uint256" },
  { name: "decisionLog", type: "address" },
] as const;
const STAGE_DECISION_FIELDS = [...DECISION_FIELDS.slice(0, 2), { name: "stage", type: "uint8" }, ...DECISION_FIELDS.slice(2)];

interface PaymentInfo {
  operator: Address;
  payer: Address;
  receiver: Address;
  token: Address;
  maxAmount: bigint;
  preApprovalExpiry: number;
  authorizationExpiry: number;
  refundExpiry: number;
  minFeeBps: number;
  maxFeeBps: number;
  feeReceiver: Address;
  salt: bigint;
}

interface Signed {
  task: Hex;
  paymentInfoHash: Hex;
  stage?: number;
  accepted: boolean;
  isFinal: boolean;
  confidenceBps: number;
  decisionId: bigint;
  decisionLog: Address;
}

/** What BrainChain's contract says it did, from its event. */
interface Settlement {
  contract: Address;
  outcome: "captured" | "returned" | "refused";
  hash: Hex;
  task: Hex;
  decisionId: bigint;
  decisionLog: Address;
  stage?: number;
}

export interface PaymentReport {
  payment: {
    /** The escrow's id for the payment. */
    id: Hex;
    chain: string;
    chainId: number;
    contract: Address;
    /** The transaction checked. */
    settledIn: Hex;
    /** `refused` is a stage settled with nothing paid. Its amount goes back once every stage is decided. */
    outcome: Settlement["outcome"];
    /** From 1, as the job's plan lists them. */
    stage?: number;
    stages?: number;
    payer?: Address;
    receiver?: Address;
    /** All the payer signed for, in the token's smallest units. */
    amount?: string;
    token?: Address;
    symbol?: string;
    decimals?: number;
  };
  /** What the payment's chain says, held to BrainChain's log. */
  checks: Check[];
  /** The decision the payment moved on, checked as any decision is. Empty for a payment returned without one. */
  decisions: (DecisionReport & { set: string })[];
}

const short = (value: string) => `${value.slice(0, 6)}…${value.slice(-4)}`;
const percent = (bps: number) => `${bps / 100}%`;

/** The escrow's getHash. */
export function paymentId(info: PaymentInfo, chainId: number): Hex {
  const inner = keccak256(encodeAbiParameters([{ type: "bytes32" }, ...infoTuple], [PAYMENT_INFO_TYPEHASH, info]));
  return keccak256(encodeAbiParameters([{ type: "uint256" }, { type: "address" }, { type: "bytes32" }], [BigInt(chainId), ESCROW, inner]));
}

/**
 * The signed decision behind a settlement. Anyone may submit one, also through a wallet contract, so it is looked for
 * anywhere in the transaction's calldata. The payment's hash says whether what was decoded is the call that settled it.
 */
function signedCall(input: Hex, s: Settlement, chainId: number): { info: PaymentInfo; signed: Signed; signature: Hex } | undefined {
  for (const item of callsAbi) {
    const selector = toFunctionSelector(item).slice(2);
    for (let at = input.indexOf(selector, 2); at >= 0; at = input.indexOf(selector, at + 1)) {
      if (at % 2 !== 0) continue;
      try {
        const { args } = decodeFunctionData({ abi: [item], data: `0x${input.slice(at)}` });
        const [info, signed, signature] = args as unknown as [PaymentInfo, Signed, Hex];
        if (paymentId(info, chainId) === s.hash && signed.decisionId === s.decisionId && signed.stage === s.stage) return { info, signed, signature };
      } catch {
        // Bytes that only look like the call.
      }
    }
  }
  return undefined;
}

/** Throws when no chain holds the transaction, or it settled no payment BrainChain decides. Anything else is a check. */
export async function verifyPayment(ctx: Context, chains: readonly PaymentChain[], tx: Hex, named?: Address): Promise<PaymentReport> {
  const found = await Promise.all(
    chains.map(async (chain) => {
      try {
        return { chain, receipt: await chain.client.getTransactionReceipt({ hash: tx }) };
      } catch (error) {
        return { chain, error };
      }
    }),
  );
  const held = found.find((f) => f.receipt);
  if (!held?.receipt) {
    const unread = found.find((f) => !(f.error instanceof TransactionReceiptNotFoundError));
    if (unread) throw unread.error;
    throw new Error(`No transaction ${tx} on ${chains.map((c) => c.name).join(" or ")}`);
  }
  const { chain, receipt } = held;
  const { client, chainId } = chain;
  if (receipt.status !== "success") throw new Error(`Transaction ${tx} on ${chain.name} reverted, so it moved no payment`);

  const contracts = named ? [named] : chain.contracts;
  if (contracts.length === 0) throw new Error(`This version lists no BrainChain escrow contract on ${chain.name}. Name the one the payment was made under with --contract`);
  const ours = receipt.logs.filter((log) => contracts.some((c) => isAddressEqual(c, log.address)));
  const settlements: Settlement[] = [
    ...parseEventLogs({ abi: judgedEvents, logs: ours }).map(({ address, eventName, args }) => ({ ...args, hash: args.paymentInfoHash, contract: address, outcome: eventName === "Captured" ? ("captured" as const) : ("returned" as const) })),
    ...parseEventLogs({ abi: stagedEvents, logs: ours }).flatMap(({ address, eventName, args }) =>
      eventName === "Voided" ? [] : [{ ...args, hash: args.paymentInfoHash, contract: address, outcome: eventName === "Captured" ? ("captured" as const) : ("refused" as const) }],
    ),
  ].map(({ contract, outcome, hash, task, decisionId, decisionLog, ...rest }) => ({ contract, outcome, hash, task, decisionId, decisionLog, ...("stage" in rest ? { stage: rest.stage } : {}) }));
  const byEscrow = parseEventLogs({ abi: escrowAbi, logs: receipt.logs.filter((log) => isAddressEqual(log.address, ESCROW)) });
  const [s, ...others] = settlements;
  if (!s) {
    if (byEscrow.some((log) => log.eventName === "PaymentReclaimed")) throw new Error(`In transaction ${tx} on ${chain.name} a payer took a payment back from the escrow after its deadline. No decision moved it`);
    throw new Error(`Transaction ${tx} on ${chain.name} releases or returns no payment held under ${contracts.join(" or ")}`);
  }
  if (others.length > 0) throw new Error(`Transaction ${tx} on ${chain.name} settles ${settlements.length} payments or stages, and this version checks a transaction that settles one`);

  const report: PaymentReport = {
    payment: { id: s.hash, chain: chain.name, chainId, contract: s.contract, settledIn: tx, outcome: s.outcome, ...(s.stage === undefined ? {} : { stage: s.stage + 1 }) },
    checks: [],
    decisions: [],
  };
  const add = (name: string, state: Check["status"], message: string) => void report.checks.push({ name, status: state, message: clean(message) });
  const check = (name: string, pass: boolean, ok: string, otherwise: string) => add(name, pass ? "ok" : "fail", pass ? ok : otherwise);
  if (chain.contracts.some((c) => isAddressEqual(c, s.contract))) add("contract", "ok", `contract: ${s.contract} is BrainChain's on ${chain.name}`);
  else add("contract", "skip", `contract: ${s.contract} is the one you named. This version lists no such BrainChain contract on ${chain.name}, so it cannot say the contract is BrainChain's`);

  const { input } = await client.getTransaction({ hash: tx });
  const call = signedCall(input, s, chainId);
  if (!call) {
    add("payment", "error", `payment ${short(s.hash)}: the transaction's calldata does not show the payment's terms or the signed decision, so neither can be checked`);
    return report;
  }
  const { info, signed, signature } = call;
  const staged = s.stage !== undefined;
  const contract = { address: s.contract, abi: contractAbi } as const;
  const [token, brain, store, plan, settled, state] = await Promise.all([
    tokenOf(client, info.token),
    client.readContract({ ...contract, functionName: "brainOf", args: [s.hash] }),
    client.readContract({ address: ESCROW, abi: escrowAbi, functionName: "getTokenStore", args: [s.contract] }),
    staged ? client.readContract({ ...contract, functionName: "planOf", args: [info.salt] }) : undefined,
    staged ? client.readContract({ ...contract, functionName: "settled", args: [s.hash] }) : 0n,
    client.readContract({ address: ESCROW, abi: escrowAbi, functionName: "paymentState", args: [s.hash] }),
  ]);
  const amount = (units: bigint) => `${token.decimals === undefined ? `${units} units` : formatUnits(units, token.decimals)} ${token.symbol ?? `of ${short(info.token)}`}`;
  Object.assign(report.payment, { payer: info.payer, receiver: info.receiver, amount: info.maxAmount.toString(), token: info.token, ...token });

  // The payer's signature covers the salt, which packs one task's terms or is the hash of a plan of stages.
  const salt = toHex(info.salt, { size: 32 });
  let terms = { task: slice(salt, 0, 24), barBps: Number((info.salt >> 48n) & 0xffffn), amount: info.maxAmount };
  if (plan) {
    const [barBps, stages] = plan;
    const stage = stages[s.stage!];
    if (!stage || keccak256(encodeAbiParameters(planTuple, [barBps, stages])) !== salt) {
      add("payment", "fail", `payment ${short(s.hash)}: the plan the contract holds for it is not the one its payer signed`);
      return report;
    }
    report.payment.stages = stages.length;
    terms = { task: stage.task, barBps, amount: stage.amount };
  }
  const what = staged ? `stage ${s.stage! + 1} of ${report.payment.stages}, ${amount(terms.amount)} of ` : "";
  check(
    "payment",
    isAddressEqual(info.operator, s.contract) && terms.task === s.task && signed.task === s.task,
    `payment ${short(s.hash)}: ${what}${amount(info.maxAmount)} from ${short(info.payer)}, held for ${short(info.receiver)}'s work at a bar of ${percent(terms.barBps)}, all signed by the payer`,
    `payment ${short(s.hash)}: the terms its payer signed name another contract or task than the settlement does`,
  );

  const signer = await recoverTypedDataAddress({
    domain: { name: staged ? "StagedCapture" : "JudgedCapture", version: "1", chainId, verifyingContract: s.contract },
    types: { Decision: staged ? STAGE_DECISION_FIELDS : DECISION_FIELDS } as TypedData,
    primaryType: "Decision",
    message: { ...signed },
    signature,
  }).catch(() => undefined);
  const { timestamp } = await client.getBlock({ blockNumber: receipt.blockNumber });
  const set = ctx.network.sets.find((x) => isAddressEqual(x.log, signed.decisionLog));
  if (!set || !isAddressEqual(s.decisionLog, signed.decisionLog)) {
    add("decision", "fail", `decision: the settlement names DecisionLog ${signed.decisionLog}, which is none of BrainChain's`);
    return report;
  }
  const bound = signer !== undefined && isAddressEqual(signer, brain);
  check(
    "signer",
    bound && (await brainNamedBy(ctx, set, signer, timestamp)),
    `signer: ${short(brain)} signed the decision. The payment was bound to that key when it was held, and the DecisionLog had named it BrainChain's`,
    bound ? `signer: ${signer} signed the decision, but DecisionLog ${short(set.log)} had never named it BrainChain's key` : `signer: the decision was not signed by ${brain}, the key the payment is bound to`,
  );

  const clears = signed.accepted && signed.confidenceBps >= terms.barBps;
  const verdict = `${signed.accepted ? "accepted" : "not accepted"} at ${percent(signed.confidenceBps)}, with a bar of ${percent(terms.barBps)}`;
  if (signed.decisionId === 0n) {
    check(
      "decision",
      !signed.accepted && signed.confidenceBps === 0,
      "decision: none. BrainChain signed that the work was not accepted and named no decision, as it does for a task that ended before it was graded",
      "decision: BrainChain signed an outcome for the work and named no decision for it",
    );
  } else {
    await heldToLog();
  }
  check(
    "outcome",
    clears === (s.outcome === "captured"),
    clears ? `outcome: ${verdict}, so the ${staged ? "stage" : "payment"} is paid` : `outcome: ${signed.decisionId === 0n ? "with no accepted work" : verdict}, so ${staged ? "the stage pays nothing" : "the payment goes back"}`,
    `outcome: ${verdict}, but the ${staged ? "stage" : "payment"} was ${s.outcome}`,
  );
  checkPaid();
  return report;

  /** The signed outcome against the DecisionLog, and against the board for a task on it. */
  async function heldToLog(): Promise<void> {
    const id = signed.decisionId;
    const on = { ...ctx, set: set! };
    const log = { address: set!.log, abi: decisionLogAbi } as const;
    if (id > (await ctx.client.readContract({ ...log, functionName: "count" }))) return add("decision", "fail", `decision: the settlement names decision ${id}, which DecisionLog ${short(set!.log)} (set ${set!.key}) does not hold`);
    const entry = await ctx.client.readContract({ ...log, functionName: "get", args: [id] });
    const yes = entry.answer === YES;
    const filter = { address: set!.board, abi: taskBoardAbi, args: { decisionId: id }, fromBlock: BigInt(set!.fromBlock), strict: true } as const;
    const [graded, ruled, appealed] = await Promise.all([
      ctx.client.getContractEvents({ ...filter, eventName: "WorkGraded" }),
      ctx.client.getContractEvents({ ...filter, eventName: "Ruled" }),
      ctx.client.getContractEvents({ ...filter, eventName: "AppealRuled" }),
    ]);
    const task = [...graded, ...ruled, ...appealed][0]?.args.id;
    const judged = entry.kind === GRADE || entry.kind === RULING;
    // A task's own bar can be higher than the payment's, so a refusal of a confident accept is left to the board.
    const agrees = judged && signed.isFinal && entry.confidenceBps === signed.confidenceBps && (signed.accepted ? yes : task !== undefined || !yes || entry.confidenceBps < terms.barBps);
    const recorded = `${judged ? (yes ? "accept" : "reject") : "no judgment of work"} at ${percent(entry.confidenceBps)}`;
    check(
      "decision",
      agrees,
      `decision: BrainChain's DecisionLog holds decision ${id} (set ${set!.key}) as ${recorded}, the confidence and answer the payment moved on`,
      `decision: BrainChain signed "${signed.accepted ? "accepted" : "not accepted"}" at ${percent(signed.confidenceBps)} for the payment, but its DecisionLog holds decision ${id} (set ${set!.key}) as ${recorded}`,
    );
    if (task !== undefined) await heldToBoard(task);
    const checked = await verifyDecision(on, id, undefined, task === undefined ? { payment: s!.task } : undefined).catch(
      (error: unknown): DecisionReport => ({ id: Number(id), checks: [{ name: "rpc", status: "error", message: `could not check decision ${id}: ${errorMessage(error)}` }] }),
    );
    report.decisions.push({ ...checked, set: set!.key });
  }

  /** The payment moves as the task did: on the last decision the board applied with confidence, and to the same side. */
  async function heldToBoard(task: bigint): Promise<void> {
    const about = { address: set!.board, abi: taskBoardAbi, args: { id: task }, fromBlock: BigInt(set!.fromBlock), strict: true } as const;
    const [graded, ruled, appealed, paid, refunded] = await Promise.all([
      ctx.client.getContractEvents({ ...about, eventName: "WorkGraded" }),
      ctx.client.getContractEvents({ ...about, eventName: "Ruled" }),
      ctx.client.getContractEvents({ ...about, eventName: "AppealRuled" }),
      ctx.client.getContractEvents({ ...about, eventName: "BountyPaid" }),
      ctx.client.getContractEvents({ ...about, eventName: "BountyRefunded" }),
    ]);
    const stands = [...graded, ...[...ruled, ...appealed].filter((e) => e.args.confident)].at(-1)?.args.decisionId;
    const ended = paid.length > 0 ? "paid the worker" : refunded.length > 0 ? "refunded the task" : "has not settled the task";
    check(
      "task",
      stands === signed.decisionId && (signed.accepted ? paid.length > 0 : refunded.length > 0),
      `task: the board ${ended} for task ${task} on decision ${stands}, the last one it applied with confidence`,
      `task: the payment moved on decision ${signed.decisionId} as ${signed.accepted ? "accepted" : "not accepted"}, but task ${task} stands on decision ${stands} and the board ${ended}`,
    );
  }

  /** The escrow's own events and the token's transfers, in the same transaction. */
  function checkPaid(): void {
    const moved = parseEventLogs({ abi: transferAbi, logs: receipt!.logs.filter((log) => isAddressEqual(log.address, info.token)) });
    const sent = (to: Address, value: bigint) => moved.some(({ args }) => isAddressEqual(args.from, store) && isAddressEqual(args.to, to) && args.value === value);
    const mine = byEscrow.filter((log) => log.args.paymentInfoHash === s!.hash);
    const captured = mine.flatMap((log) => (log.eventName === "PaymentCaptured" ? [log.args] : []));
    const returned = mine.flatMap((log) => (log.eventName === "PaymentVoided" ? [log.args.amount] : []));
    const back = returned.reduce((sum, value) => sum + value, 0n);
    const backArrived = returned.every((value) => sent(info.payer, value));
    const parts: string[] = [];
    let right: boolean;
    if (s!.outcome === "captured") {
      const fee = (terms.amount * BigInt(info.minFeeBps)) / 10_000n;
      right = captured.length === 1 && captured[0]!.amount === terms.amount && captured[0]!.feeAmount === fee && sent(info.receiver, terms.amount - fee) && (fee === 0n || sent(info.feeReceiver, fee));
      parts.push(`${amount(terms.amount - fee)} went to ${short(info.receiver)}${fee > 0n ? ` and the ${amount(fee)} fee the payer signed to ${short(info.feeReceiver)}` : ""}`);
    } else {
      right = captured.length === 0;
    }
    if (!staged) {
      right &&= s!.outcome === "captured" ? returned.length === 0 : returned.length === 1 && back === info.maxAmount && backArrived;
      if (s!.outcome === "returned") parts.push(`all ${amount(info.maxAmount)} went back to the payer, ${short(info.payer)}`);
    } else if (returned.length > 0) {
      // What was ever captured stays refundable on the escrow, since StagedCapture has no refund call.
      right &&= returned.length === 1 && backArrived && back + state[2] === info.maxAmount;
      parts.push(`${amount(back)}, all that was held for refused stages, went back to the payer, ${short(info.payer)}`);
    } else {
      const decided = settled.toString(2).replaceAll("0", "").length;
      if (s!.outcome === "refused") parts.push(`nothing moved yet: the stage's ${amount(terms.amount)} goes back once every stage is decided`);
      parts.push(`${decided} of ${report.payment.stages} stages are decided now`);
    }
    check("paid", right, `paid: ${parts.join(", and ")}`, `paid: transaction ${tx} does not move the payment as the decision requires`);
  }
}
