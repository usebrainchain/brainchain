import { Interface, ZeroHash, getAddress, isHexString, keccak256 } from "ethers";
import { authorizeDigest, postDigest, revokeDigest, withdrawDigest } from "./intents.mjs";
import { expandKey, verifySignature } from "./signer.mjs";

export const CONTEXT_VERSION = "brainchain.account-context.v1";
export const REQUEST_VERSION = "brainchain.account-intent.v1";
export const ENVELOPE_VERSION = "brainchain.signed-account-intent.v1";
const SUITE = "ML-DSA-65";
const account = new Interface([
  "function authorize((bytes32 keyHash,uint128 perPostCap,uint128 totalCap,uint64 validAfter,uint64 validUntil) grant,uint256 nonce,uint64 expiry,bytes key,bytes signature)",
  "function postTask(bytes32 id,uint128 bounty,uint64 deadline,bytes32 briefHash,string briefURI,uint256 nonce,uint64 expiry,bytes key,bytes signature)",
  "function revoke(bytes32 id,uint256 nonce,uint64 expiry,bytes key,bytes signature)",
  "function withdraw(address to,uint256 amount,uint256 nonce,uint64 expiry,bytes key,bytes signature)",
]);

function fields(value, required, label, optional = []) {
  if (!value || typeof value !== "object" || Array.isArray(value)
    || required.some((key) => !Object.hasOwn(value, key))
    || Object.keys(value).some((key) => !required.includes(key) && !optional.includes(key))) {
    throw new Error(`Unexpected ${label} fields`);
  }
}

function uint(value, bits, label) {
  if (typeof value !== "string" || !/^(0|[1-9][0-9]*)$/.test(value) || BigInt(value) >= 1n << BigInt(bits)) {
    throw new Error(`Invalid ${label}: use an unsigned decimal string`);
  }
  return value;
}

function hash(value, label) {
  if (!isHexString(value, 32) || value.toLowerCase() === ZeroHash) throw new Error(`Invalid ${label}`);
  return value.toLowerCase();
}

function context(value) {
  fields(value, ["chainId", "account", "board", "token"], "request context");
  if (value.chainId !== "274630") throw new Error("Only BrainChain testnet intents are supported");
  return {
    chainId: value.chainId,
    account: getAddress(value.account),
    board: getAddress(value.board),
    token: getAddress(value.token),
  };
}

function trustedContext(value) {
  fields(value, ["version", "suite", "chainId", "account", "board", "token", "ownerKeyHash"], "trusted context", ["delegation"]);
  if (value.version !== CONTEXT_VERSION || value.suite !== SUITE) throw new Error("Unsupported account context");
  const domain = context({ chainId: value.chainId, account: value.account, board: value.board, token: value.token });
  let delegation;
  if (value.delegation !== undefined) {
    fields(value.delegation, ["id", "keyHash"], "trusted delegation");
    delegation = { id: hash(value.delegation.id, "delegation id"), keyHash: hash(value.delegation.keyHash, "delegation key") };
  }
  return { ...domain, ownerKeyHash: hash(value.ownerKeyHash, "owner key"), delegation };
}

export function prepareIntent(input, trusted, now = Math.floor(Date.now() / 1000)) {
  fields(input, ["version", "suite", "context", "action", "parameters"], "intent");
  if (input.version !== REQUEST_VERSION || input.suite !== SUITE) throw new Error("Unsupported intent version or suite");
  const domain = context(input.context);
  const expected = trustedContext(trusted);
  for (const key of ["chainId", "account", "board", "token"]) {
    if (domain[key] !== expected[key]) throw new Error(`Intent ${key} differs from trusted context`);
  }
  const p = input.parameters;
  let parameters, digest, method, args;
  let signerKeyHash = expected.ownerKeyHash;
  switch (input.action) {
    case "authorize": {
      fields(p, ["grant", "nonce", "expiry"], "authorize");
      fields(p.grant, ["keyHash", "perPostCap", "totalCap", "validAfter", "validUntil"], "grant");
      const grant = {
        keyHash: hash(p.grant.keyHash, "grant key"),
        perPostCap: uint(p.grant.perPostCap, 128, "perPostCap"),
        totalCap: uint(p.grant.totalCap, 128, "totalCap"),
        validAfter: uint(p.grant.validAfter, 64, "validAfter"),
        validUntil: uint(p.grant.validUntil, 64, "validUntil"),
      };
      if (BigInt(grant.perPostCap) === 0n || BigInt(grant.totalCap) < BigInt(grant.perPostCap)
        || BigInt(grant.validUntil) <= BigInt(grant.validAfter) || BigInt(grant.validUntil) < BigInt(now)) {
        throw new Error("Invalid grant limits or validity window");
      }
      parameters = { grant, nonce: uint(p.nonce, 256, "nonce"), expiry: uint(p.expiry, 64, "expiry") };
      digest = authorizeDigest(domain, grant, parameters.nonce, parameters.expiry);
      method = "authorize";
      args = [grant, parameters.nonce, parameters.expiry];
      break;
    }
    case "post": {
      fields(p, ["id", "bounty", "deadline", "briefHash", "briefURI", "nonce", "expiry"], "post");
      if (typeof p.briefURI !== "string" || Buffer.byteLength(p.briefURI) > 4096) throw new Error("Invalid brief URI");
      parameters = {
        id: hash(p.id, "delegation id"), bounty: uint(p.bounty, 128, "bounty"),
        deadline: uint(p.deadline, 64, "deadline"), briefHash: hash(p.briefHash, "briefHash"),
        briefURI: p.briefURI, nonce: uint(p.nonce, 256, "nonce"), expiry: uint(p.expiry, 64, "expiry"),
      };
      if (!expected.delegation || parameters.id !== expected.delegation.id) throw new Error("Post requires its independently trusted delegation");
      if (BigInt(parameters.bounty) === 0n || BigInt(parameters.deadline) <= BigInt(now)) throw new Error("Invalid bounty or deadline");
      signerKeyHash = expected.delegation.keyHash;
      digest = postDigest(domain, parameters);
      method = "postTask";
      args = [parameters.id, parameters.bounty, parameters.deadline, parameters.briefHash, parameters.briefURI, parameters.nonce, parameters.expiry];
      break;
    }
    case "revoke": {
      fields(p, ["id", "nonce", "expiry"], "revoke");
      parameters = { id: hash(p.id, "delegation id"), nonce: uint(p.nonce, 256, "nonce"), expiry: uint(p.expiry, 64, "expiry") };
      digest = revokeDigest(domain, parameters.id, parameters.nonce, parameters.expiry);
      method = "revoke";
      args = [parameters.id, parameters.nonce, parameters.expiry];
      break;
    }
    case "withdraw": {
      fields(p, ["to", "amount", "nonce", "expiry"], "withdraw");
      parameters = { to: getAddress(p.to), amount: uint(p.amount, 256, "amount"), nonce: uint(p.nonce, 256, "nonce"), expiry: uint(p.expiry, 64, "expiry") };
      if (parameters.to === "0x0000000000000000000000000000000000000000" || parameters.to === domain.account || BigInt(parameters.amount) === 0n) {
        throw new Error("Invalid withdrawal recipient or amount");
      }
      digest = withdrawDigest(domain, parameters.to, parameters.amount, parameters.nonce, parameters.expiry);
      method = "withdraw";
      args = [parameters.to, parameters.amount, parameters.nonce, parameters.expiry];
      break;
    }
    default: throw new Error("Unsupported account action");
  }
  if (BigInt(parameters.expiry) < BigInt(now)) throw new Error("Intent has expired");
  return {
    request: { version: REQUEST_VERSION, suite: SUITE, context: domain, action: input.action, parameters },
    signerKeyHash, digest, method, args,
  };
}

function transaction(prepared, publicKey, signature) {
  const key = expandKey(publicKey);
  if (keccak256(key) !== prepared.signerKeyHash) throw new Error("Signer differs from trusted account or delegation key");
  if (!verifySignature(publicKey, prepared.digest, signature)) throw new Error("Invalid intent signature");
  return {
    chainId: prepared.request.context.chainId, to: prepared.request.context.account, value: "0",
    data: account.encodeFunctionData(prepared.method, [...prepared.args, key, signature]),
  };
}

export function signIntent(signer, input, trusted, now) {
  const prepared = prepareIntent(input, trusted, now);
  if (signer.keyHash !== prepared.signerKeyHash) throw new Error("Signer differs from trusted account or delegation key");
  const signature = signer.sign(prepared.digest);
  return {
    version: ENVELOPE_VERSION, request: prepared.request, digest: prepared.digest,
    publicKey: signer.publicKey, signature, transaction: transaction(prepared, signer.publicKey, signature),
  };
}

export function verifyIntent(envelope, trusted, now) {
  fields(envelope, ["version", "request", "digest", "publicKey", "signature", "transaction"], "signed intent");
  if (envelope.version !== ENVELOPE_VERSION) throw new Error("Unsupported signed intent version");
  const prepared = prepareIntent(envelope.request, trusted, now);
  if (envelope.digest !== prepared.digest) throw new Error("Intent digest mismatch");
  const expected = transaction(prepared, envelope.publicKey, envelope.signature);
  fields(envelope.transaction, ["chainId", "to", "value", "data"], "transaction");
  for (const key of Object.keys(expected)) {
    if (envelope.transaction[key] !== expected[key]) throw new Error(`Transaction ${key} mismatch`);
  }
  return expected;
}
