// The evidence file a contract upgrade is proposed with, held to the chain and to the Lean proofs it names.

import { createHash } from "node:crypto";

import { isAddress, type Address, type PublicClient } from "viem";

import { canonicalStringify } from "./canonical.js";
import { clean, errorMessage, readSource, type Check } from "./verify.js";

/** The contracts of a set, by the names ContractSets gives them. */
export const SET_CONTRACTS = {
  log: "DecisionLog",
  executor: "DecisionExecutor",
  board: "TaskBoard",
  models: "ModelRegistry",
  staking: "WorkerStaking",
  bonds: "ProposalBonds",
  gate: "GuardianGate",
} as const;
export type SetContract = keyof typeof SET_CONTRACTS;
const ROLES = Object.keys(SET_CONTRACTS) as SetContract[];

const MAX_EVIDENCE_BYTES = 64 * 1024;
const MAX_KIT_BYTES = 256 * 1024;
const MAX_KITS = 64;
/** What a Lean proof may rest on; `sorryAx` or an axiom of its own would prove anything. */
const AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

interface Kit {
  contract: SetContract;
  /** The kit's folder in the proofs repository. */
  path: string;
  /** The SHA-256 of kit.json's canonical JSON, which is how lean-check names a kit. */
  kit: string;
  /** The SHA-256 of the kit's verdicts.json. */
  verdicts: string;
}

export interface Evidence {
  format: 1;
  release: string;
  chainId: number;
  contracts: Record<SetContract, { address: Address; codeSha256: string }>;
  proofs: { repository: string; commit: string; kits: Kit[] };
  tests: { repository: string; commit: string; command: string; passed: number; failed: number; skipped: number };
}

export interface UpgradeReport {
  from: string;
  /** The SHA-256 of the file's bytes: the `evidenceHash` a proposal names. */
  evidenceHash: string;
  evidence: Evidence;
  checks: Check[];
}

export interface UpgradeOptions {
  /** Where files at a commit are read, in place of raw.githubusercontent.com. */
  raw?: string;
}

const isRecord = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value);
const isText = (value: unknown): value is string => typeof value === "string" && value.trim() !== "" && value.length <= 200;
const isHash = (value: unknown): value is string => typeof value === "string" && /^[0-9a-f]{64}$/.test(value);
const isCommit = (value: unknown): value is string => typeof value === "string" && /^[0-9a-f]{40}$/.test(value);
const isCount = (value: unknown): value is number => Number.isSafeInteger(value) && (value as number) >= 0;
const REPOSITORY = /^https:\/\/github\.com\/([\w-]+\/[\w-][\w.-]*)$/;
const PATH = /^[\w-][\w.-]*(\/[\w-][\w.-]*)*$/;
const sha256 = (bytes: Uint8Array | string): string => createHash("sha256").update(bytes).digest("hex");
const plural = (n: number, noun: string): string => `${n} ${noun}${n === 1 ? "" : "s"}`;

function parse(bytes: Uint8Array): unknown {
  try {
    return JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(bytes));
  } catch {
    return undefined;
  }
}

/** The evidence in a file, or what is wrong with it. */
export function parseEvidence(value: unknown): Evidence | string {
  if (!isRecord(value)) return "it is not a JSON object";
  if (value.format !== 1) return "its format is not 1";
  if (!isText(value.release)) return "it names no release";
  if (!isCount(value.chainId)) return "it names no chainId";
  const { contracts, proofs, tests } = value;
  if (!isRecord(contracts)) return "it lists no contracts";
  for (const role of ROLES) {
    const contract = contracts[role];
    if (!isRecord(contract) || typeof contract.address !== "string" || !isAddress(contract.address, { strict: false }) || !isHash(contract.codeSha256)) {
      return `contracts.${role} needs an address and the code's SHA-256`;
    }
  }
  if (!isRecord(proofs) || !Array.isArray(proofs.kits) || typeof proofs.repository !== "string" || !REPOSITORY.test(proofs.repository) || !isCommit(proofs.commit)) {
    return "proofs needs a GitHub repository, a full commit and its kits";
  }
  if (proofs.kits.length === 0) return "it names no Lean proof";
  if (proofs.kits.length > MAX_KITS) return `it names more than ${MAX_KITS} proof kits`;
  for (const kit of proofs.kits as unknown[]) {
    if (!isRecord(kit) || !ROLES.includes(kit.contract as SetContract) || typeof kit.path !== "string" || !PATH.test(kit.path) || !isHash(kit.kit) || !isHash(kit.verdicts)) {
      return "each proof kit needs a contract of the set, its path, and the SHA-256 of the kit and of its verdicts";
    }
  }
  if (!isRecord(tests) || typeof tests.repository !== "string" || !REPOSITORY.test(tests.repository) || !isCommit(tests.commit) || !isText(tests.command) || ![tests.passed, tests.failed, tests.skipped].every(isCount)) {
    return "tests needs a GitHub repository, a full commit, the command, and how many passed, failed and were skipped";
  }
  return value as unknown as Evidence;
}

/** Thrown when a proof does not hold for the bytes, as against a file that could not be read. */
class Unproved extends Error {}

/** The theorems the Lean kernel accepted for `kit`, each about the bytes the evidence names. */
async function theorems(client: PublicClient, evidence: Evidence, kit: Kit, raw: string): Promise<string[]> {
  const base = `${raw}/${REPOSITORY.exec(evidence.proofs.repository)![1]}/${evidence.proofs.commit}/${kit.path}`;
  const [kitBytes, verdictBytes] = await Promise.all(["kit.json", "verdicts.json"].map((name) => readSource(client, `${base}/${name}`, "proof kit", MAX_KIT_BYTES)));
  const file = parse(kitBytes!);
  const run = parse(verdictBytes!);
  if (!isRecord(file) || sha256(canonicalStringify(file)) !== kit.kit) throw new Unproved(`${kit.path}/kit.json is not the kit the evidence names`);
  if (!isRecord(run) || sha256(verdictBytes!) !== kit.verdicts) throw new Unproved(`${kit.path}/verdicts.json is not the file the evidence names`);

  const { address, codeSha256 } = evidence.contracts[kit.contract];
  const about = file.contract;
  if (!isRecord(about) || about.chainId !== evidence.chainId || String(about.address).toLowerCase() !== address.toLowerCase() || about.codeSha256 !== codeSha256) {
    throw new Unproved(`${kit.path} is about other code: it pins ${isRecord(about) ? `${clean(String(about.address))} on chain ${clean(String(about.chainId))}` : "no contract"}`);
  }
  if (run.kit !== kit.kit) throw new Unproved(`${kit.path}/verdicts.json is the run of another kit`);
  const verdicts = Array.isArray(run.verdicts) ? (run.verdicts as unknown[]) : [];
  if (verdicts.length === 0) throw new Unproved(`${kit.path}/verdicts.json holds no verdict`);
  return verdicts.map((v) => {
    const name = isRecord(v) && isText(v.decl) ? clean(v.decl) : "a verdict without a name";
    if (!isRecord(v) || v.accepted !== true) throw new Unproved(`${name} was not accepted`);
    if (v.codeSha256 !== codeSha256) throw new Unproved(`${name} was checked against other code`);
    const other = Array.isArray(v.axioms) ? v.axioms.find((axiom) => !AXIOMS.has(axiom as string)) : "an unlisted axiom";
    if (other !== undefined) throw new Unproved(`${name} rests on ${clean(String(other))}`);
    return name;
  });
}

/** Throws when the file cannot be read or is no evidence file; what it claims is a check each. */
export async function readEvidence(client: PublicClient, source: string): Promise<Pick<UpgradeReport, "from" | "evidenceHash" | "evidence">> {
  const bytes = await readSource(client, source, "evidence file", MAX_EVIDENCE_BYTES);
  const evidence = parseEvidence(parse(bytes));
  if (typeof evidence === "string") throw new Error(`${clean(source)} is not an upgrade's evidence file: ${evidence}`);
  return { from: clean(source), evidenceHash: `0x${sha256(bytes)}`, evidence };
}

export async function verifyUpgrade(client: PublicClient, read: Awaited<ReturnType<typeof readEvidence>>, options: UpgradeOptions = {}): Promise<UpgradeReport> {
  const { evidence } = read;
  const raw = options.raw ?? "https://raw.githubusercontent.com";

  const code = ROLES.map(async (role): Promise<Check> => {
    const { address, codeSha256 } = evidence.contracts[role];
    const name = `code-${role}`;
    try {
      const deployed = await client.getCode({ address });
      if (deployed === undefined) return { name, status: "fail", message: `${SET_CONTRACTS[role]}: ${address} has no code on chain ${evidence.chainId}` };
      const actual = sha256(Buffer.from(deployed.slice(2), "hex"));
      return actual === codeSha256
        ? { name, status: "ok", message: `${SET_CONTRACTS[role]}: the code at ${address} has SHA-256 ${codeSha256}` }
        : { name, status: "fail", message: `${SET_CONTRACTS[role]}: the code at ${address} has SHA-256 ${actual}, not ${codeSha256}` };
    } catch (error) {
      return { name, status: "error", message: `${SET_CONTRACTS[role]}: could not read its code: ${errorMessage(error)}` };
    }
  });

  const proofs = ROLES.map(async (role): Promise<Check> => {
    const name = `proofs-${role}`;
    const kits = evidence.proofs.kits.filter((kit) => kit.contract === role);
    if (kits.length === 0) return { name, status: "skip", message: `${SET_CONTRACTS[role]}: the evidence names no Lean proof about it` };
    const results = await Promise.allSettled(kits.map((kit) => theorems(client, evidence, kit, raw)));
    const failures = results.flatMap((r) => (r.status === "rejected" ? [r.reason as unknown] : []));
    // A proof that fails says more than a file that did not load, whichever comes first.
    const failure = failures.find((error) => error instanceof Unproved) ?? failures[0];
    if (failure !== undefined) return { name, status: failure instanceof Unproved ? "fail" : "error", message: `${SET_CONTRACTS[role]}: ${errorMessage(failure)}` };
    const proved = new Set(results.flatMap((r) => (r.status === "fulfilled" ? r.value : [])));
    return { name, status: "ok", message: `${SET_CONTRACTS[role]}: ${plural(proved.size, "theorem")} about this code accepted by the Lean kernel` };
  });

  const t = evidence.tests;
  const counts = `${t.passed} passed, ${t.failed} failed, ${t.skipped} skipped`;
  const tests: Check =
    t.failed > 0 || t.passed === 0
      ? { name: "tests", status: "fail", message: `tests: the evidence reports ${counts}` }
      : { name: "tests", status: "skip", message: `tests: the evidence reports ${counts}. To check it, run \`${clean(t.command)}\` at ${t.repository}/tree/${t.commit}` };

  return { ...read, checks: [...(await Promise.all(code)), ...(await Promise.all(proofs)), tests] };
}
