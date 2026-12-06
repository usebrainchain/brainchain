import { constants } from "node:fs";
import { open } from "node:fs/promises";
import { Wallet } from "ethers";

async function privateFile(path, limit) {
  const file = await open(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const info = await file.stat();
    if (!info.isFile() || info.uid !== process.getuid() || (info.mode & 0o077) !== 0 || info.size === 0 || info.size > limit) {
      throw new Error("Expected a bounded, owned private file without group or public access");
    }
    const buffer = Buffer.alloc(limit + 1);
    let length = 0;
    while (length < buffer.length) {
      const { bytesRead } = await file.read(buffer, length, buffer.length - length, null);
      if (!bytesRead) break;
      length += bytesRead;
    }
    if (length > limit) { buffer.fill(0); throw new Error("Private file exceeds size limit"); }
    const result = Buffer.from(buffer.subarray(0, length));
    buffer.fill(0);
    return result;
  } finally {
    await file.close();
  }
}

export async function readPassphrase(path) {
  return privateFile(path, 1024);
}

export async function readRelayer(keystorePath, passwordPath) {
  const encrypted = await privateFile(keystorePath, 64 * 1024);
  const password = await privateFile(passwordPath, 1024);
  try {
    const json = encrypted.toString("utf8");
    let parsed;
    try { parsed = JSON.parse(json); }
    catch { throw new Error("Invalid relayer keystore JSON"); }
    const crypto = parsed.crypto ?? parsed.Crypto;
    const kdf = crypto?.kdfparams;
    if (parsed.version !== 3 || crypto?.cipher !== "aes-128-ctr" || crypto?.kdf !== "scrypt"
      || !Number.isSafeInteger(kdf?.n) || kdf.n < 2 || kdf.n > 262144 || (kdf.n & (kdf.n - 1)) !== 0
      || !Number.isSafeInteger(kdf.r) || kdf.r < 1 || kdf.r > 8
      || !Number.isSafeInteger(kdf.p) || kdf.p < 1 || kdf.p > 4 || kdf.dklen !== 32) {
      throw new Error("Unsupported relayer keystore profile");
    }
    let end = password.length;
    if (password[end - 1] === 10) --end;
    if (password[end - 1] === 13) --end;
    if (!end) throw new Error("Empty relayer passphrase");
    try { return await Wallet.fromEncryptedJson(json, password.subarray(0, end)); }
    catch { throw new Error("Could not unlock relayer keystore"); }
  } finally {
    encrypted.fill(0);
    password.fill(0);
  }
}
