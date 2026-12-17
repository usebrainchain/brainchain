import { randomBytes } from "node:crypto";
import { slh_dsa_sha2_192s as slh } from "@noble/post-quantum/slh-dsa.js";
import { getBytes, hexlify, isHexString, keccak256, toUtf8Bytes } from "ethers";
import { transcript } from "../reference/transcript.mjs";

export const SUITE = "SLH-DSA-SHA2-192s";
export const SIGNATURE_CONTEXT = "brainchain.slh-dsa-sha2-192s.local.v1";
export const KEY_BYTES = 48;
export const SIGNATURE_BYTES = 16_224;
/** The capped verifier refuses a signature whose seven layers walk more WOTS+ chain steps than this. */
export const MAX_CHAIN_STEPS = 3_300;
/**
 * Signing attempts before the signer gives up. A fresh signature walks more than MAX_CHAIN_STEPS with
 * probability 2.7e-13, below 2^-41 (uniform-hash model), so a second attempt is already never expected;
 * the bound keeps a fault from turning into an unbounded loop.
 */
export const MAX_SIGNING_ATTEMPTS = 4;
const MAX_ATTEMPTS_LIMIT = 16;
const context = toUtf8Bytes(SIGNATURE_CONTEXT);

/**
 * WOTS+ chain steps the verifier walks for this signature, and whether FIPS 205 accepts it, from the
 * reference transcript. Returns null for keys, digests or signatures of the wrong shape.
 */
export function chainSteps(publicKey, digest, signature) {
  if (!isHexString(publicKey, KEY_BYTES) || !isHexString(digest, 32) || !isHexString(signature, SIGNATURE_BYTES)) return null;
  const walk = transcript(getBytes(publicKey), getBytes(signature), getBytes(digest), context);
  return { steps: walk.chainSteps, valid: walk.valid };
}

/**
 * An SLH-DSA-SHA2-192s signer for 32-byte intent digests. Each signature uses fresh 24-byte
 * randomness (opt_rand). A signature that would walk more than maxChainSteps is discarded and the
 * digest signed again, at most maxAttempts times in total; then the signer throws. There is no other
 * suite to fall back to. maxChainSteps can only be lowered (tests use that to force re-signing).
 */
export function createSigner(seed, { maxChainSteps = MAX_CHAIN_STEPS, maxAttempts = MAX_SIGNING_ATTEMPTS, entropy = randomBytes } = {}) {
  if (seed !== undefined && (!(seed instanceof Uint8Array) || seed.length !== 72)) {
    throw new Error("An SLH-DSA-SHA2-192s seed must be 72 bytes");
  }
  if (!Number.isInteger(maxChainSteps) || maxChainSteps < 0 || maxChainSteps > MAX_CHAIN_STEPS) {
    throw new Error(`maxChainSteps must be an integer from 0 to ${MAX_CHAIN_STEPS}`);
  }
  if (!Number.isInteger(maxAttempts) || maxAttempts < 1 || maxAttempts > MAX_ATTEMPTS_LIMIT) {
    throw new Error(`maxAttempts must be an integer from 1 to ${MAX_ATTEMPTS_LIMIT}`);
  }
  if (typeof entropy !== "function") throw new Error("entropy must be a function");
  const seedCopy = seed === undefined ? randomBytes(72) : Uint8Array.from(seed);
  let pair;
  try {
    pair = slh.keygen(seedCopy);
  } finally {
    seedCopy.fill(0);
  }
  const { publicKey, secretKey } = pair;
  const key = hexlify(publicKey);
  let destroyed = false;

  function signReport(digest) {
    if (destroyed) throw new Error("Signer has been destroyed");
    if (!isHexString(digest, 32)) throw new Error("Expected a 32-byte digest");
    const rejected = [];
    for (let attempt = 1; attempt <= maxAttempts; attempt++) {
      const random = entropy(24);
      if (!(random instanceof Uint8Array) || random.length !== 24) throw new Error("entropy must return 24 bytes");
      let signature;
      try {
        signature = hexlify(slh.sign(getBytes(digest), secretKey, { context, extraEntropy: random }));
      } finally {
        random.fill(0);
      }
      const walk = chainSteps(key, digest, signature);
      if (!walk?.valid) throw new Error("A fresh signature failed verification; refusing to continue");
      if (walk.steps <= maxChainSteps) return { signature, chainSteps: walk.steps, attempts: attempt, rejectedSteps: rejected };
      rejected.push(walk.steps);
    }
    throw new Error(`No signature within ${maxChainSteps} WOTS+ chain steps after ${maxAttempts} attempts`);
  }

  return Object.freeze({
    suite: SUITE,
    signatureContext: SIGNATURE_CONTEXT,
    publicKey: key,
    keyHash: keccak256(key),
    maxChainSteps,
    maxAttempts,
    sign(digest) {
      return signReport(digest).signature;
    },
    signReport,
    destroy() {
      secretKey.fill(0);
      destroyed = true;
    },
  });
}

/** FIPS 205 verification as the capped verifier applies it: also false above MAX_CHAIN_STEPS. */
export function verifySignature(publicKey, digest, signature) {
  if (!isHexString(publicKey, KEY_BYTES) || !isHexString(digest, 32) || !isHexString(signature, SIGNATURE_BYTES)) {
    return false;
  }
  if (!slh.verify(getBytes(signature), getBytes(digest), getBytes(publicKey), { context })) return false;
  return chainSteps(publicKey, digest, signature).steps <= MAX_CHAIN_STEPS;
}
