import assert from "node:assert/strict";
import { createCipheriv, scryptSync } from "node:crypto";
import { chmod, copyFile, mkdir, mkdtemp, readFile, rm, stat, symlink, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { id } from "ethers";
import { createKeystore, inspectKeystore, readKeystore } from "../sdk/keystore.mjs";
import { createSigner, verifySignature } from "../sdk/signer.mjs";

const password = Buffer.from("test-only passphrase, not an operator credential");

async function fixture(t) {
  const directory = await mkdtemp(join(tmpdir(), "pq-keystore-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const path = join(directory, "root.json");
  const identity = await createKeystore(path, password);
  return { directory, path, identity, value: JSON.parse(await readFile(path, "utf8")) };
}

async function replace(path, value) {
  await writeFile(path, JSON.stringify(value), { mode: 0o600 });
}

function flipped(hex) {
  return hex.slice(0, -1) + (hex.at(-1) === "0" ? "1" : "0");
}

test("an encrypted backup restores the same identity and signing authority", async (t) => {
  const { directory, path, identity, value } = await fixture(t);
  assert.equal((await stat(path)).mode & 0o777, 0o600);
  assert.equal(identity.authenticated, true);
  assert.equal(identity.suite, "ML-DSA-65");
  assert.deepEqual(await inspectKeystore(path), { ...identity, authenticated: false });
  assert.deepEqual(Object.keys(value).sort(), ["cipher", "format", "kdf", "keyHash", "publicKey", "publicKeyHash", "suite"]);
  const original = await readKeystore(path, password);
  const digest = id("backup restore proof of possession");
  assert(verifySignature(identity.publicKey, digest, original.sign(digest)));
  assert(Object.isFrozen(original));
  const originalSign = original.sign;
  original.destroy();
  original.destroy();
  assert.throws(() => originalSign(digest), /destroyed/);
  const backup = join(directory, "restored.json");
  await copyFile(path, backup);
  await rm(path);
  const restored = await readKeystore(backup, password);
  try {
    assert.equal(restored.publicKeyHash, identity.publicKeyHash);
    assert.equal(restored.keyHash, identity.keyHash);
    assert(verifySignature(identity.publicKey, digest, restored.sign(digest)));
    assert(!verifySignature(identity.publicKey, id("different intent"), restored.sign(digest)));
  } finally {
    restored.destroy();
  }
});

test("wrong passwords and tampered encrypted material never produce a signer", async (t) => {
  const { path, value } = await fixture(t);
  await assert.rejects(readKeystore(path, Buffer.from("wrong passphrase")), /authentication failed/);
  for (const [section, field] of [["cipher", "ciphertext"], ["cipher", "tag"], ["cipher", "iv"], ["kdf", "salt"]]) {
    const changed = structuredClone(value);
    changed[section][field] = flipped(changed[section][field]);
    await replace(path, changed);
    await assert.rejects(readKeystore(path, password), /authentication failed/, field);
  }
  const other = createSigner(new Uint8Array(32).fill(17));
  try {
    const changed = { ...value, publicKey: other.publicKey, publicKeyHash: other.publicKeyHash, keyHash: other.keyHash };
    await replace(path, changed);
    assert.equal((await inspectKeystore(path)).authenticated, false);
    await assert.rejects(readKeystore(path, password), /authentication failed/);
  } finally {
    other.destroy();
  }
});

test("the seed must regenerate the authenticated public identity", async (t) => {
  const { path, value } = await fixture(t);
  const key = scryptSync(password, Buffer.from(value.kdf.salt.slice(2), "hex"), 32, {
    N: 131072, r: 8, p: 1, maxmem: 256 * 1024 * 1024,
  });
  const unrelatedSeed = new Uint8Array(32).fill(34);
  try {
    const cipher = createCipheriv("aes-256-gcm", key, Buffer.from(value.cipher.iv.slice(2), "hex"), { authTagLength: 16 });
    cipher.setAAD(Buffer.from(JSON.stringify([
      value.format, value.suite, value.publicKey, value.publicKeyHash, value.keyHash,
      value.kdf.name, value.kdf.N, value.kdf.r, value.kdf.p, value.kdf.salt,
      value.cipher.name, value.cipher.iv,
    ])));
    value.cipher.ciphertext = "0x" + Buffer.concat([cipher.update(unrelatedSeed), cipher.final()]).toString("hex");
    value.cipher.tag = "0x" + cipher.getAuthTag().toString("hex");
    await replace(path, value);
    await assert.rejects(readKeystore(path, password), /seed does not match/);
  } finally {
    key.fill(0);
    unrelatedSeed.fill(0);
  }
});

test("hostile format, KDF costs and oversized files fail before key derivation", async (t) => {
  const { path, value } = await fixture(t);
  const cases = [
    { ...value, format: "brainchain.pq-keystore.v2" },
    { ...value, suite: "SLH-DSA" },
    { ...value, owner: "extra field" },
    { ...value, kdf: { ...value.kdf, N: 2 ** 31 } },
    { ...value, kdf: { ...value.kdf, N: 1024 } },
    { ...value, kdf: { ...value.kdf, p: 99 } },
    { ...value, kdf: { ...value.kdf, r: 0 } },
    { ...value, kdf: { ...value.kdf, maxmem: 2 ** 40 } },
    { ...value, cipher: { ...value.cipher, tag: "0x00" } },
    { ...value, cipher: { ...value.cipher, ciphertext: "0x00" } },
    { ...value, publicKeyHash: flipped(value.publicKeyHash) },
    { ...value, keyHash: flipped(value.keyHash) },
  ];
  for (const changed of cases) {
    await replace(path, changed);
    // An invalid password type would fail later if parsing reached the KDF.
    await assert.rejects(readKeystore(path, null), /keystore (format|KDF|cipher|public)/);
  }
  await writeFile(path, Buffer.alloc(16_385, 32));
  await assert.rejects(readKeystore(path, null), /file size/);
  await writeFile(path, "{");
  await assert.rejects(readKeystore(path, null), /JSON/);
});

test("creation never overwrites existing files or follows a keyfile symlink", async (t) => {
  const { directory, path } = await fixture(t);
  const original = await readFile(path);
  await assert.rejects(createKeystore(path, password), { code: "EEXIST" });
  assert.deepEqual(await readFile(path), original);
  const link = join(directory, "linked.json");
  await symlink(path, link);
  await assert.rejects(createKeystore(link, password), { code: "EEXIST" });
  await assert.rejects(readKeystore(link, password), { code: "ELOOP" });
  await assert.rejects(inspectKeystore(link), { code: "ELOOP" });
  assert.deepEqual(await readFile(path), original);
  const absent = join(directory, "absent.json");
  const dangling = join(directory, "dangling.json");
  await symlink(absent, dangling);
  await assert.rejects(createKeystore(dangling, password), { code: "EEXIST" });
  await assert.rejects(stat(absent), { code: "ENOENT" });
  const directoryLink = join(directory, "linked-directory");
  await symlink(directory, directoryLink);
  await assert.rejects(createKeystore(join(directoryLink, "key.json"), password));
  await assert.rejects(stat(join(directory, "key.json")), { code: "ENOENT" });
});

test("private permissions and byte passphrases are enforced without mutating caller secrets", async (t) => {
  const { directory, path } = await fixture(t);
  await chmod(path, 0o644);
  await assert.rejects(readKeystore(path, password), /0600/);
  await assert.rejects(inspectKeystore(path), /0600/);
  await chmod(path, 0o600);
  for (const invalid of ["text passphrase", Buffer.alloc(0), Buffer.alloc(1025), null]) {
    await assert.rejects(readKeystore(path, invalid), /Passphrase/);
  }
  const before = Buffer.from(password);
  const signer = await readKeystore(path, password);
  signer.destroy();
  assert.deepEqual(password, before);
  const publicDirectory = join(directory, "public");
  await mkdir(publicDirectory, { mode: 0o755 });
  await chmod(publicDirectory, 0o755);
  await assert.rejects(createKeystore(join(publicDirectory, "key.json"), password), /0700/);
  await assert.rejects(readKeystore(directory, password), /regular file/);
});

test("destroying a signer leaves the caller's seed intact and prevents further use", () => {
  const seed = new Uint8Array(32).fill(19);
  const signer = createSigner(seed);
  const digest = id("retained caller seed");
  assert(verifySignature(signer.publicKey, digest, signer.sign(digest)));
  assert.deepEqual(seed, new Uint8Array(32).fill(19));
  signer.destroy();
  assert.throws(() => signer.sign(digest), /destroyed/);
  assert.deepEqual(seed, new Uint8Array(32).fill(19));
});
