import { ml_dsa65 } from "@noble/post-quantum/ml-dsa.js";
import { getBytes, hexlify, isHexString, keccak256 } from "ethers";
import { publicKeyToBlob65 } from "../lib/ethdilithium/js/mldsa65.js";

export const KEY_BYTES = 1952;
export const EXPANDED_KEY_BYTES = 38112;
export const SIGNATURE_BYTES = 3309;

export function expandKey(publicKey) {
  if (!isHexString(publicKey, KEY_BYTES)) throw new Error("Expected a 1952-byte ML-DSA-65 public key");
  return publicKeyToBlob65(getBytes(publicKey));
}

export function createSigner(seed) {
  if (seed !== undefined && (!(seed instanceof Uint8Array) || seed.length !== 32)) {
    throw new Error("An ML-DSA-65 seed must be 32 bytes");
  }
  const seedCopy = seed === undefined ? undefined : Uint8Array.from(seed);
  let pair;
  try {
    pair = ml_dsa65.keygen(seedCopy);
  } finally {
    seedCopy?.fill(0);
  }
  const { publicKey, secretKey } = pair;
  const key = hexlify(publicKey);
  const expandedKey = expandKey(key);
  let destroyed = false;
  return Object.freeze({
    suite: "ML-DSA-65",
    publicKey: key,
    publicKeyHash: keccak256(key),
    expandedKey,
    keyHash: keccak256(expandedKey),
    sign(digest) {
      if (destroyed) throw new Error("Signer has been destroyed");
      if (!isHexString(digest, 32)) throw new Error("Expected a 32-byte digest");
      return hexlify(ml_dsa65.sign(getBytes(digest), secretKey));
    },
    destroy() {
      secretKey.fill(0);
      destroyed = true;
    },
  });
}

export function verifySignature(publicKey, digest, signature) {
  if (!isHexString(publicKey, KEY_BYTES) || !isHexString(digest, 32) || !isHexString(signature, SIGNATURE_BYTES)) {
    return false;
  }
  return ml_dsa65.verify(getBytes(signature), getBytes(digest), getBytes(publicKey));
}
