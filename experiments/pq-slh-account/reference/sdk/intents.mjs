import { AbiCoder, concat, getAddress, id, isHexString, keccak256, toUtf8Bytes } from "ethers";

const coder = AbiCoder.defaultAbiCoder();
const DOMAIN = id("BrainchainPQAgentAccountV1_MLDSA65(uint256 chainId,address account,address board,address token)");
const AUTHORIZE = id("Authorize(bytes32 keyHash,uint128 perPostCap,uint128 totalCap,uint64 validAfter,uint64 validUntil,uint256 nonce,uint64 expiry)");
const POST = id("Post(bytes32 id,uint128 bounty,uint64 deadline,bytes32 briefHash,bytes32 briefURIHash,uint256 nonce,uint64 expiry)");
const REVOKE = id("Revoke(bytes32 id,uint256 nonce,uint64 expiry)");
const WITHDRAW = id("Withdraw(address to,uint256 amount,uint256 nonce,uint64 expiry)");

function uint(value, bits, label) {
  if (typeof value === "number" && !Number.isSafeInteger(value)) throw new Error(`Invalid ${label}`);
  if (!["bigint", "number", "string"].includes(typeof value) || !/^(0|[1-9][0-9]*)$/.test(String(value))) {
    throw new Error(`Invalid ${label}`);
  }
  const parsed = BigInt(value);
  if (parsed >= 1n << BigInt(bits)) throw new Error(`Invalid ${label}`);
  return parsed;
}

function hash(value, label) {
  if (!isHexString(value, 32)) throw new Error(`Invalid ${label}`);
  return value;
}

export function domainSeparator(context) {
  return keccak256(coder.encode(
    ["bytes32", "uint256", "address", "address", "address"],
    [DOMAIN, uint(context.chainId, 256, "chainId"), getAddress(context.account), getAddress(context.board), getAddress(context.token)],
  ));
}

function digest(context, types, values) {
  return keccak256(concat(["0x1901", domainSeparator(context), keccak256(coder.encode(types, values))]));
}

export function authorizeDigest(context, grant, nonce, expiry) {
  return digest(context,
    ["bytes32", "bytes32", "uint128", "uint128", "uint64", "uint64", "uint256", "uint64"],
    [AUTHORIZE, hash(grant.keyHash, "keyHash"), uint(grant.perPostCap, 128, "perPostCap"),
      uint(grant.totalCap, 128, "totalCap"), uint(grant.validAfter, 64, "validAfter"),
      uint(grant.validUntil, 64, "validUntil"), uint(nonce, 256, "nonce"), uint(expiry, 64, "expiry")],
  );
}

export function postDigest(context, post) {
  if (typeof post.briefURI !== "string") throw new Error("Invalid briefURI");
  return digest(context,
    ["bytes32", "bytes32", "uint128", "uint64", "bytes32", "bytes32", "uint256", "uint64"],
    [POST, hash(post.id, "delegation id"), uint(post.bounty, 128, "bounty"), uint(post.deadline, 64, "deadline"),
      hash(post.briefHash, "briefHash"), keccak256(toUtf8Bytes(post.briefURI)), uint(post.nonce, 256, "nonce"),
      uint(post.expiry, 64, "expiry")],
  );
}

export function revokeDigest(context, delegationId, nonce, expiry) {
  return digest(context, ["bytes32", "bytes32", "uint256", "uint64"],
    [REVOKE, hash(delegationId, "delegation id"), uint(nonce, 256, "nonce"), uint(expiry, 64, "expiry")]);
}

export function withdrawDigest(context, to, amount, nonce, expiry) {
  return digest(context, ["bytes32", "address", "uint256", "uint256", "uint64"],
    [WITHDRAW, getAddress(to), uint(amount, 256, "amount"), uint(nonce, 256, "nonce"), uint(expiry, 64, "expiry")]);
}
