import assert from "node:assert/strict";
import { chmod, mkdtemp, rm, symlink, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { Wallet, encryptKeystoreJson } from "ethers";
import { readPassphrase, readRelayer } from "../sdk/relayer.mjs";

test("relayer unlock uses private files and handles a password-file line ending", async () => {
  const directory = await mkdtemp(join(tmpdir(), "pq-relayer-"));
  try {
    const wallet = Wallet.createRandom();
    const password = Buffer.from("test passphrase with spaces");
    const json = await encryptKeystoreJson({ address: wallet.address, privateKey: wallet.privateKey }, password, { scrypt: { N: 1024, r: 8, p: 1 } });
    const keyPath = join(directory, "key.json"), passwordPath = join(directory, "password");
    await writeFile(keyPath, json, { mode: 0o600 });
    await writeFile(passwordPath, Buffer.concat([password, Buffer.from("\n")]), { mode: 0o600 });
    assert.equal((await readRelayer(keyPath, passwordPath)).address, wallet.address);
    assert.deepEqual(await readPassphrase(passwordPath), Buffer.concat([password, Buffer.from("\n")]));
    await writeFile(passwordPath, "wrong");
    await assert.rejects(readRelayer(keyPath, passwordPath), /Could not unlock/);
    await chmod(passwordPath, 0o644);
    await assert.rejects(readRelayer(keyPath, passwordPath), /private file/);
    await chmod(passwordPath, 0o600);
    const alias = join(directory, "alias");
    await symlink(passwordPath, alias);
    await assert.rejects(readRelayer(keyPath, alias));
    const hostile = JSON.parse(json);
    hostile.Crypto.kdfparams.n = 2 ** 30;
    await writeFile(keyPath, JSON.stringify(hostile));
    await assert.rejects(readRelayer(keyPath, passwordPath), /Unsupported relayer/);
    await writeFile(keyPath, 'operator-secret-not-json');
    await assert.rejects(readRelayer(keyPath, passwordPath), (error) => {
      assert.equal(error.message, 'Invalid relayer keystore JSON');
      return true;
    });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});
