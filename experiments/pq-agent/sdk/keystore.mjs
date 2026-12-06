import { createCipheriv, createDecipheriv, randomBytes, scrypt } from "node:crypto";
import { constants } from "node:fs";
import { open } from "node:fs/promises";
import { dirname } from "node:path";
import { promisify } from "node:util";
import { keccak256 } from "ethers";
import { createSigner, expandKey } from "./signer.mjs";

const FORMAT = "brainchain.pq-keystore.v1";
const SUITE = "ML-DSA-65";
const MAX_FILE_BYTES = 16_384;
const KDF = Object.freeze({ name: "scrypt", N: 131072, r: 8, p: 1 });
const derive = promisify(scrypt);

function exactKeys(value, fields) {
  return value !== null && typeof value === "object" && !Array.isArray(value)
    && Object.keys(value).sort().join() === [...fields].sort().join();
}

function hex(value, bytes) {
  return typeof value === "string" && value.length === 2 + bytes * 2 && /^0x[0-9a-f]+$/.test(value);
}

function encode(bytes) {
  return "0x" + Buffer.from(bytes).toString("hex");
}

function decode(value) {
  return Buffer.from(value.slice(2), "hex");
}

function identity(value, authenticated) {
  return Object.freeze({
    suite: SUITE,
    publicKey: value.publicKey,
    publicKeyHash: value.publicKeyHash,
    keyHash: value.keyHash,
    authenticated,
  });
}

function validate(value) {
  if (!exactKeys(value, ["format", "suite", "publicKey", "publicKeyHash", "keyHash", "kdf", "cipher"])
    || value.format !== FORMAT || value.suite !== SUITE) {
    throw new Error("Unsupported keystore format or signature suite");
  }
  if (!exactKeys(value.kdf, ["name", "N", "r", "p", "salt"])
    || Object.keys(KDF).some((field) => value.kdf[field] !== KDF[field]) || !hex(value.kdf.salt, 32)) {
    throw new Error("Unsupported keystore KDF parameters");
  }
  if (!exactKeys(value.cipher, ["name", "iv", "ciphertext", "tag"])
    || value.cipher.name !== "aes-256-gcm" || !hex(value.cipher.iv, 12)
    || !hex(value.cipher.ciphertext, 32) || !hex(value.cipher.tag, 16)) {
    throw new Error("Invalid keystore cipher parameters");
  }
  if (!hex(value.publicKey, 1952) || !hex(value.publicKeyHash, 32) || !hex(value.keyHash, 32)
    || keccak256(value.publicKey) !== value.publicKeyHash || keccak256(expandKey(value.publicKey)) !== value.keyHash) {
    throw new Error("Invalid keystore public identity");
  }
  return value;
}

function authenticatedData(value) {
  return Buffer.from(JSON.stringify([
    value.format, value.suite, value.publicKey, value.publicKeyHash, value.keyHash,
    value.kdf.name, value.kdf.N, value.kdf.r, value.kdf.p, value.kdf.salt,
    value.cipher.name, value.cipher.iv,
  ]));
}

async function deriveKey(password, salt) {
  if (!(password instanceof Uint8Array) || password.length === 0 || password.length > 1024) {
    throw new Error("Passphrase must be 1 to 1024 bytes in a Uint8Array");
  }
  const copy = Buffer.from(password);
  try {
    return await derive(copy, salt, 32, { N: KDF.N, r: KDF.r, p: KDF.p, maxmem: 256 * 1024 * 1024 });
  } finally {
    copy.fill(0);
  }
}

function owned(info) {
  return typeof process.getuid === "function" && info.uid === process.getuid();
}

async function readFile(path) {
  const file = await open(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const info = await file.stat();
    if (!info.isFile() || !owned(info) || (info.mode & 0o777) !== 0o600) {
      throw new Error("Keystore must be an owned regular file with mode 0600");
    }
    if (info.size === 0 || info.size > MAX_FILE_BYTES) throw new Error("Invalid keystore file size");
    const buffer = Buffer.alloc(MAX_FILE_BYTES + 1);
    let length = 0;
    while (length < buffer.length) {
      const { bytesRead } = await file.read(buffer, length, buffer.length - length, length);
      if (bytesRead === 0) break;
      length += bytesRead;
    }
    if (length > MAX_FILE_BYTES) throw new Error("Invalid keystore file size");
    let value;
    try { value = JSON.parse(buffer.subarray(0, length).toString("utf8")); }
    catch { throw new Error("Invalid keystore JSON"); }
    return validate(value);
  } finally {
    await file.close();
  }
}

export async function inspectKeystore(path) {
  return identity(await readFile(path), false);
}

export async function createKeystore(path, password) {
  const directory = await open(dirname(path), constants.O_RDONLY | constants.O_DIRECTORY | constants.O_NOFOLLOW);
  let seed;
  let signer;
  let key;
  try {
    const info = await directory.stat();
    if (!info.isDirectory() || !owned(info) || (info.mode & 0o077) !== 0) {
      throw new Error("Create the keystore in an owned private directory with mode 0700");
    }
    seed = randomBytes(32);
    signer = createSigner(seed);
    const salt = randomBytes(32);
    const iv = randomBytes(12);
    key = await deriveKey(password, salt);
    const value = {
      format: FORMAT,
      suite: SUITE,
      publicKey: signer.publicKey,
      publicKeyHash: signer.publicKeyHash,
      keyHash: signer.keyHash,
      kdf: { ...KDF, salt: encode(salt) },
      cipher: { name: "aes-256-gcm", iv: encode(iv) },
    };
    const cipher = createCipheriv("aes-256-gcm", key, iv, { authTagLength: 16 });
    cipher.setAAD(authenticatedData(value));
    value.cipher.ciphertext = encode(Buffer.concat([cipher.update(seed), cipher.final()]));
    value.cipher.tag = encode(cipher.getAuthTag());
    const file = await open(path, constants.O_WRONLY | constants.O_CREAT | constants.O_EXCL | constants.O_NOFOLLOW, 0o600);
    try {
      await file.chmod(0o600);
      await file.writeFile(JSON.stringify(value, null, 2) + "\n");
      await file.sync();
    } finally {
      await file.close();
    }
    await directory.sync();
    return identity(value, true);
  } finally {
    seed?.fill(0);
    key?.fill(0);
    signer?.destroy();
    await directory.close();
  }
}

export async function readKeystore(path, password) {
  const value = await readFile(path);
  const key = await deriveKey(password, decode(value.kdf.salt));
  let seed;
  try {
    const decipher = createDecipheriv("aes-256-gcm", key, decode(value.cipher.iv), { authTagLength: 16 });
    decipher.setAAD(authenticatedData(value));
    decipher.setAuthTag(decode(value.cipher.tag));
    seed = decipher.update(decode(value.cipher.ciphertext));
    try { decipher.final(); }
    catch { throw new Error("Keystore authentication failed; wrong passphrase or modified file"); }
    const signer = createSigner(seed);
    if (signer.publicKey !== value.publicKey || signer.publicKeyHash !== value.publicKeyHash || signer.keyHash !== value.keyHash) {
      signer.destroy();
      throw new Error("Keystore seed does not match its public identity");
    }
    return signer;
  } finally {
    seed?.fill(0);
    key.fill(0);
  }
}
