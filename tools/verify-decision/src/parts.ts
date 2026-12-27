import { getAddress, isAddress, isHash, isHex, pad, parseAbi, recoverMessageAddress, zeroHash, type Address, type Hex, type PublicClient } from "viem";

import { taskBoardAbi } from "./abi.js";
import { currentEpoch, errorMessage, type AgentName, type Check, type Context, type Identity } from "./verify.js";

/** A share of a task's work done by another agent, signed by the account that holds that agent. */
export interface Part {
  agent: AgentName;
  account: Address;
  /** keccak256 of the part's bytes as the helper handed it over. */
  hash: Hex;
  signature: Hex;
}

/** The parts a hired worker says other agents did, signed by the worker over the result the board holds. */
export interface PartsStatement {
  version: 1;
  chainId: number;
  board: Address;
  task: string;
  worker: Address;
  resultHash: Hex;
  parts: Part[];
  signature: Hex;
}

type Job = Pick<PartsStatement, "chainId" | "board" | "task" | "worker">;

export interface PartsReport {
  statement: PartsStatement;
  checks: Check[];
}

export const MAX_PARTS = 20;
export const MAX_STATEMENT_BYTES = 64 * 1024;

const walletAbi = parseAbi(["function getAgentWallet(uint256 agentId) view returns (address)"]);

const same = (a: string, b: string): boolean => a.toLowerCase() === b.toLowerCase();
const agentLine = (a: AgentName): string => `eip155:${a.chainId}:${a.registry.toLowerCase()}:${a.id}`;
const jobLines = (job: Job): string[] => [`chain ${job.chainId}`, `board ${job.board.toLowerCase()}`, `task ${job.task}`, `worker ${job.worker.toLowerCase()}`];

/** What a helper signs, as brainchain-worker's sign-part writes it. */
export const partMessage = (job: Job, part: Omit<Part, "signature">): string =>
  ["BrainChain part v1", ...jobLines(job), `agent ${agentLine(part.agent)}`, `account ${part.account.toLowerCase()}`, `hash ${part.hash.toLowerCase()}`].join("\n");

/** What the worker signs, as brainchain-worker's name-helpers writes it: every part in order, so none can be added or dropped. */
export const partsMessage = (s: Omit<PartsStatement, "signature">): string =>
  ["BrainChain parts v1", ...jobLines(s), `result ${s.resultHash.toLowerCase()}`, ...s.parts.map((p) => `part ${p.hash.toLowerCase()} ${agentLine(p.agent)} ${p.account.toLowerCase()}`)].join("\n");

const isObject = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value);
const holdsOnly = (value: Record<string, unknown>, names: string[]): boolean => Object.keys(value).length === names.length && names.every((name) => Object.hasOwn(value, name));
const isAccount = (value: unknown): value is Address => typeof value === "string" && isAddress(value, { strict: false });
const isHash32 = (value: unknown): value is Hex => typeof value === "string" && isHash(value);
const isSignature = (value: unknown): value is Hex => typeof value === "string" && isHex(value) && value.length === 132;
const isChain = (value: unknown): value is number => Number.isSafeInteger(value) && (value as number) > 0;
const isUint = (value: unknown): value is string => typeof value === "string" && /^(0|[1-9]\d{0,77})$/.test(value) && BigInt(value) >> 256n === 0n;

function partFault(value: unknown): string | undefined {
  if (!isObject(value) || !holdsOnly(value, ["agent", "account", "hash", "signature"])) return "holds other fields than agent, account, hash and signature";
  const { agent, account, hash, signature } = value;
  if (!isObject(agent) || !holdsOnly(agent, ["chainId", "registry", "id"]) || !isChain(agent.chainId) || !isAccount(agent.registry) || !isUint(agent.id)) return "names no ERC-8004 agent by chainId, registry and id";
  if (!isAccount(account)) return "names no account";
  if (!isHash32(hash)) return "holds no 32-byte hash";
  if (!isSignature(signature)) return "holds no 65-byte signature";
  return undefined;
}

/** Reads a statement, or throws with what keeps the value from being one. */
export function parseParts(value: unknown): PartsStatement {
  const refuse = (why: string): never => {
    throw new Error(`This is not a statement of parts: ${why}`);
  };
  if (!isObject(value)) return refuse("it is not a JSON object");
  if (!holdsOnly(value, ["version", "chainId", "board", "task", "worker", "resultHash", "parts", "signature"])) return refuse("it holds other fields than version, chainId, board, task, worker, resultHash, parts and signature");
  if (value.version !== 1) return refuse("its version is not 1");
  if (!isChain(value.chainId)) return refuse("it names no chain");
  if (!isAccount(value.board)) return refuse("it names no board");
  if (!isUint(value.task) || value.task === "0") return refuse("it names no task");
  if (!isAccount(value.worker)) return refuse("it names no worker");
  if (!isHash32(value.resultHash)) return refuse("it holds no result hash");
  if (!isSignature(value.signature)) return refuse("it holds no 65-byte signature by the worker");
  const { parts } = value;
  if (!Array.isArray(parts) || parts.length < 1 || parts.length > MAX_PARTS) return refuse(`it holds ${Array.isArray(parts) ? parts.length : "no"} parts, and it takes 1 to ${MAX_PARTS}`);
  for (const [i, part] of parts.entries()) {
    const fault = partFault(part);
    if (fault) return refuse(`part ${i + 1} ${fault}`);
  }
  const named = new Set((parts as Part[]).map((p) => `${agentLine(p.agent)} ${p.hash.toLowerCase()}`));
  if (named.size < parts.length) return refuse("it names one agent for the same part twice");
  return value as unknown as PartsStatement;
}

const signedBy = async (message: string, signature: Hex, account: Address): Promise<boolean> =>
  same(await recoverMessageAddress({ message, signature }).catch(() => ""), account);

/** Whether an account controls an agent's id now, or is its registered wallet. An id bound to an NFT has only the NFT's holder, as BrainChain reads it. */
async function holds(client: PublicClient, identity: { chainId: number; registry: Address; adapters: readonly Address[] }, id: bigint, account: Address): Promise<boolean> {
  const epoch = await currentEpoch(client, identity, id);
  if (!epoch) return false;
  if (same(epoch.controller, account)) return true;
  if (epoch.bound) return false;
  return same(await client.readContract({ address: identity.registry, abi: walletAbi, functionName: "getAgentWallet", args: [id] }), account);
}

/**
 * Checks a worker's statement that other agents did parts of a task: the board
 * names that worker and that result, the worker signed the list, and each
 * helper signed its own part with an account that holds the agent named.
 */
export async function verifyParts(ctx: Pick<Context, "client" | "network">, identity: Identity, value: unknown): Promise<PartsReport> {
  const statement = parseParts(value);
  const { task, worker, resultHash } = statement;
  const checks: Check[] = [];
  const check = (name: string, ok: boolean, yes: string, no: string): void => void checks.push({ name, status: ok ? "ok" : "fail", message: ok ? yes : no });

  const set = statement.chainId === ctx.network.chainId ? ctx.network.sets.find((s) => same(s.board, statement.board)) : undefined;
  if (!set) {
    checks.push({ name: "parts-task", status: "fail", message: `task: the statement is for board ${statement.board} on chain ${statement.chainId}, which is no BrainChain board on ${ctx.network.name} this tool knows` });
  } else {
    try {
      const t = await ctx.client.readContract({ address: set.board, abi: taskBoardAbi, functionName: "get", args: [BigInt(task)] });
      const wrong = [
        ...(same(t.model, pad(worker)) ? [] : [`the board does not name ${getAddress(worker)} as its worker`]),
        ...(t.resultHash === zeroHash ? ["the board holds no result for it"] : same(t.resultHash, resultHash) ? [] : [`the board holds result ${t.resultHash}, not ${resultHash}`]),
      ];
      check("parts-task", wrong.length === 0, `task: the board names ${getAddress(worker)} as task ${task}'s worker, and holds the result the statement names`, `task: on task ${task}, ${wrong.join("; ")}`);
    } catch (error) {
      checks.push({ name: "parts-task", status: "error", message: `task: could not read task ${task} from the board: ${errorMessage(error)}` });
    }
  }
  const count = `${statement.parts.length} part${statement.parts.length === 1 ? "" : "s"}`;
  check(
    "parts-worker",
    await signedBy(partsMessage(statement), statement.signature, worker),
    `worker: ${getAddress(worker)} signed the result and the list of ${count}`,
    `worker: the signature over the result and the list of ${count} is not ${getAddress(worker)}'s`,
  );

  for (const [i, part] of statement.parts.entries()) {
    const at = `part ${i + 1}`;
    const { agent } = part;
    const account = getAddress(part.account);
    const wrong = [
      ...((await signedBy(partMessage(statement, part), part.signature, part.account)) ? [] : [`the signature on it is not ${account}'s`]),
      ...(same(part.account, worker) ? ["the worker's own account signed it, so it names no other agent"] : []),
    ];
    check("part-signature", wrong.length === 0, `${at}: ${account} signed ${part.hash} as its part of task ${task}, for this worker`, `${at}: ${wrong.join("; ")}`);

    const { client, registry, chainId, adapters } = identity;
    if (!registry || !client) {
      checks.push({ name: "part-agent", status: "skip", message: `${at}: no identity registry is known for ${ctx.network.name}, so agent ${agent.id}'s account was not checked` });
      continue;
    }
    if (agent.chainId !== chainId || !same(agent.registry, registry)) {
      checks.push({ name: "part-agent", status: "fail", message: `${at}: agent ${agent.id} is on registry ${agent.registry} on chain ${agent.chainId}, not the one BrainChain reads` });
      continue;
    }
    try {
      check(
        "part-agent",
        await holds(client, { chainId, registry, adapters }, BigInt(agent.id), part.account),
        `${at}: ${account} holds ERC-8004 agent ${agent.id} now`,
        `${at}: ${account} does not hold ERC-8004 agent ${agent.id} now. An id that has changed hands since the part was signed reads the same`,
      );
    } catch (error) {
      checks.push({ name: "part-agent", status: "error", message: `${at}: could not read agent ${agent.id} from the registry: ${errorMessage(error)}` });
    }
  }
  return { statement, checks };
}
