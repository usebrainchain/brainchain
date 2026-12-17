import { AbiCoder, getAddress, id, isHexString, keccak256, toUtf8Bytes } from "ethers";
import { KEY_BYTES, SIGNATURE_CONTEXT, SUITE, verifySignature } from "./signer.mjs";

export const RECEIPT_VERSION = "brainchain.slh-work-receipt.v1";
const coder = AbiCoder.defaultAbiCoder();
const fields = ["version", "suite", "signatureContext", "chainId", "account", "board", "taskId", "delegationId", "authorizationEpoch", "requestHash", "resultHash", "resultURI", "signerKeyHash", "issuedAt"];
const expectedFields = ["chainId", "account", "board", "taskId", "delegationId", "authorizationEpoch", "requestHash", "resultHash", "signerKeyHash"];

function uint(value, label) {
  if (typeof value !== "string" || !/^(0|[1-9][0-9]*)$/.test(value) || BigInt(value) >= 1n << 256n) {
    throw new Error(`Invalid ${label}`);
  }
  return BigInt(value);
}

export function receiptDigest(receipt) {
  if (!receipt || Object.keys(receipt).sort().join() !== [...fields].sort().join()) {
    throw new Error("Unexpected receipt fields");
  }
  if (receipt.version !== RECEIPT_VERSION) throw new Error("Unsupported receipt version");
  if (receipt.suite !== SUITE || receipt.signatureContext !== SIGNATURE_CONTEXT) throw new Error("Unsupported receipt suite or context");
  for (const field of ["delegationId", "requestHash", "resultHash", "signerKeyHash"]) {
    if (!isHexString(receipt[field], 32)) throw new Error(`Invalid ${field}`);
  }
  if (typeof receipt.resultURI !== "string" || toUtf8Bytes(receipt.resultURI).length > 4096) {
    throw new Error("Invalid result URI");
  }
  return keccak256(coder.encode(
    ["bytes32", "bytes32", "bytes32", "uint256", "address", "address", "uint256", "bytes32", "uint256", "bytes32", "bytes32", "bytes32", "bytes32", "uint256"],
    [id(RECEIPT_VERSION), id(SUITE), id(SIGNATURE_CONTEXT), uint(receipt.chainId, "chainId"), getAddress(receipt.account), getAddress(receipt.board),
      uint(receipt.taskId, "taskId"), receipt.delegationId, uint(receipt.authorizationEpoch, "authorizationEpoch"), receipt.requestHash, receipt.resultHash,
      keccak256(toUtf8Bytes(receipt.resultURI)), receipt.signerKeyHash, uint(receipt.issuedAt, "issuedAt")],
  ));
}

export function signReceipt(signer, input) {
  if (signer.suite !== SUITE || signer.signatureContext !== SIGNATURE_CONTEXT) throw new Error("Unsupported receipt signer");
  const receipt = {
    ...input, version: RECEIPT_VERSION, suite: SUITE, signatureContext: SIGNATURE_CONTEXT,
    signerKeyHash: keccak256(signer.publicKey),
  };
  return { receipt, publicKey: signer.publicKey, signature: signer.sign(receiptDigest(receipt)) };
}

// Historic signature validity does not prove that the grant is still active.
export function verifyReceipt(envelope, expected) {
  if (
    !expected || typeof expected !== "object" || Array.isArray(expected)
    || expectedFields.some((field) => !Object.hasOwn(expected, field) || expected[field] === undefined)
  ) {
    throw new Error("Expected task context and trusted signerKeyHash are required");
  }
  if (Object.keys(expected).some((field) => !fields.includes(field))) {
    throw new Error("Unexpected receipt expectation");
  }
  if (!envelope || Object.keys(envelope).sort().join() !== "publicKey,receipt,signature") return false;
  const { receipt, publicKey, signature } = envelope;
  try {
    const digest = receiptDigest(receipt);
    if (!isHexString(publicKey, KEY_BYTES) || keccak256(publicKey) !== receipt.signerKeyHash) return false;
    for (const field of new Set([...expectedFields, ...Object.keys(expected)])) {
      const actual = receipt[field];
      const wanted = expected[field];
      if (field === "account" || field === "board") {
        if (getAddress(actual) !== getAddress(wanted)) return false;
      } else if (actual !== wanted) return false;
    }
    return verifySignature(publicKey, digest, signature);
  } catch (error) {
    if (error instanceof Error) return false;
    throw error;
  }
}
