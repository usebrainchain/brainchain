import { AbiCoder, Interface, getAddress, id, isHexString, keccak256, toUtf8Bytes } from "ethers";
import { SIGNATURE_CONTEXT, SUITE } from "./signer.mjs";

const coder = AbiCoder.defaultAbiCoder();

export const SUITE_ID = id(SUITE);
export const CONTEXT_HASH = id(SIGNATURE_CONTEXT);
export const INTENT_TYPE = "BrainchainSlhIntentV1(bytes32 suite,bytes32 context,uint256 chainId,address account,uint64 epoch,bytes32 grant,bytes32 keyHash,uint64 nonce,uint64 expiry,address target,bytes4 selector,bytes32 argsHash,uint256 spendCap)";
export const INTENT_TYPEHASH = id(INTENT_TYPE);
export const INTENT_FIELDS = Object.freeze(["suite", "context", "chainId", "account", "epoch", "grant", "keyHash", "nonce", "expiry", "target", "selector", "argsHash", "spendCap"]);
const TYPES = ["bytes32", "bytes32", "bytes32", "uint256", "address", "uint64", "bytes32", "bytes32", "uint64", "uint64", "address", "bytes4", "bytes32", "uint256"];
export const ZERO_HASH = "0x" + "00".repeat(32);

// Call shapes the account hashes. The account derives target, selector and argsHash itself.
const GRANT = "(bytes32 suite,bytes32 keyHash,uint128 perPostCap,uint128 totalCap,uint64 validAfter,uint64 validUntil)";
const AUTH = "(bytes32 suite,uint64 epoch,uint64 nonce,uint64 expiry,bytes key,bytes signature)";
export const accountInterface = new Interface([
  `function authorize(${GRANT} grant, ${AUTH} auth) returns (bytes32)`,
  `function revoke(bytes32 id, ${AUTH} auth)`,
  `function revokeAll(${AUTH} auth)`,
  `function withdraw(address to, uint256 amount, ${AUTH} auth)`,
  `function postTask(bytes32 id, (uint128 bounty,uint64 deadline,bytes32 briefHash,string briefURI) task, uint256 spendCap, ${AUTH} auth) returns (uint256)`,
]);
const boardInterface = new Interface(["function post(uint128 bounty, uint64 deadline, bytes32 briefHash, string briefURI) returns (uint256)"]);
const tokenInterface = new Interface(["function transfer(address to, uint256 amount) returns (bool)"]);
export const SELECTORS = Object.freeze({
  authorize: accountInterface.getFunction("authorize").selector,
  revoke: accountInterface.getFunction("revoke").selector,
  revokeAll: accountInterface.getFunction("revokeAll").selector,
  withdraw: tokenInterface.getFunction("transfer").selector,
  postTask: boardInterface.getFunction("post").selector,
});

function uint(value, bits, label) {
  if (typeof value === "number" && !Number.isSafeInteger(value)) throw new Error(`Invalid ${label}`);
  if (!["bigint", "number", "string"].includes(typeof value) || !/^(0|[1-9][0-9]*)$/.test(String(value))) {
    throw new Error(`Invalid ${label}`);
  }
  const parsed = BigInt(value);
  if (parsed >= 1n << BigInt(bits)) throw new Error(`Invalid ${label}`);
  return parsed;
}

function word(value, label) {
  if (!isHexString(value, 32)) throw new Error(`Invalid ${label}`);
  return value.toLowerCase();
}

function selector(value) {
  if (!isHexString(value, 4)) throw new Error("Invalid selector");
  return value.toLowerCase();
}

function address(value, label) {
  try { return getAddress(value); } catch { throw new Error(`Invalid ${label}`); }
}

/** Validates every field and returns the normalized canonical intent. Unknown suites are refused. */
export function canonicalIntent(intent) {
  if (!intent || typeof intent !== "object" || Object.keys(intent).sort().join() !== [...INTENT_FIELDS].sort().join()) {
    throw new Error("Unexpected intent fields");
  }
  if (intent.suite !== SUITE_ID) throw new Error("Unsupported suite");
  if (intent.context !== CONTEXT_HASH) throw new Error("Unsupported signature context");
  return {
    suite: SUITE_ID, context: CONTEXT_HASH, chainId: uint(intent.chainId, 256, "chainId"),
    account: address(intent.account, "account"), epoch: uint(intent.epoch, 64, "epoch"), grant: word(intent.grant, "grant"),
    keyHash: word(intent.keyHash, "keyHash"), nonce: uint(intent.nonce, 64, "nonce"), expiry: uint(intent.expiry, 64, "expiry"),
    target: address(intent.target, "target"), selector: selector(intent.selector), argsHash: word(intent.argsHash, "argsHash"),
    spendCap: uint(intent.spendCap, 256, "spendCap"),
  };
}

/** The exact 448-byte canonical encoding: typehash followed by thirteen ABI words. */
export function encodeIntent(intent) {
  const c = canonicalIntent(intent);
  return coder.encode(TYPES, [INTENT_TYPEHASH, ...INTENT_FIELDS.map(field => c[field])]);
}

/** The 32-byte FIPS 205 message signed by the root or session key. */
export function intentDigest(intent) {
  return keccak256(encodeIntent(intent));
}

function argsHash(iface, name, args) {
  return keccak256("0x" + iface.encodeFunctionData(name, args).slice(10));
}

function base(context, header, fields) {
  return {
    suite: SUITE_ID, context: CONTEXT_HASH, chainId: context.chainId, account: context.account,
    epoch: header.epoch, nonce: header.nonce, expiry: header.expiry, ...fields,
  };
}

function rootIntent(context, header, target, selectorValue, hash, spendCap = 0n) {
  return base(context, header, {
    grant: ZERO_HASH, keyHash: context.ownerKeyHash, target, selector: selectorValue, argsHash: hash, spendCap,
  });
}

export function grantTuple(grant) {
  return [grant.suite, grant.keyHash, uint(grant.perPostCap, 128, "perPostCap"), uint(grant.totalCap, 128, "totalCap"),
    uint(grant.validAfter, 64, "validAfter"), uint(grant.validUntil, 64, "validUntil")];
}

export function authorizeIntent(context, grant, header) {
  const hash = keccak256(coder.encode(["bytes32", "bytes32", "uint128", "uint128", "uint64", "uint64"], grantTuple(grant)));
  return rootIntent(context, header, context.account, SELECTORS.authorize, hash);
}

export function revokeIntent(context, grantId, header) {
  return rootIntent(context, header, context.account, SELECTORS.revoke, keccak256(coder.encode(["bytes32"], [word(grantId, "grant id")])));
}

export function revokeAllIntent(context, header) {
  return rootIntent(context, header, context.account, SELECTORS.revokeAll, keccak256("0x"));
}

export function withdrawIntent(context, to, amount, header) {
  const value = uint(amount, 256, "amount");
  return rootIntent(context, header, context.token, SELECTORS.withdraw,
    argsHash(tokenInterface, "transfer", [address(to, "recipient"), value]), value);
}

export function postIntent(context, grantId, sessionKeyHash, task, spendCap, header) {
  if (typeof task.briefURI !== "string") throw new Error("Invalid briefURI");
  const args = [uint(task.bounty, 128, "bounty"), uint(task.deadline, 64, "deadline"), word(task.briefHash, "briefHash"), task.briefURI];
  return base(context, header, {
    grant: word(grantId, "grant id"), keyHash: word(sessionKeyHash, "session keyHash"), target: context.board,
    selector: SELECTORS.postTask, argsHash: argsHash(boardInterface, "post", args), spendCap: uint(spendCap, 256, "spendCap"),
  });
}

export function authTuple(header, publicKey, signature) {
  return [header.suite ?? SUITE_ID, header.epoch, header.nonce, header.expiry, publicKey, signature];
}

export function briefHashOf(text) {
  return keccak256(toUtf8Bytes(text));
}
