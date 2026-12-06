import { mkdir } from "node:fs/promises";
import { dirname } from "node:path";
import { createKeystore, inspectKeystore, readKeystore } from "../sdk/keystore.mjs";
import { argumentsFor, readPassword } from "./input.mjs";

async function main() {
  const { command, paths: [path], passwordFd } = argumentsFor({ create: 1, check: 1, inspect: 1 });
  if (command === "inspect") {
    if (passwordFd !== undefined) throw new Error("inspect does not unlock the key");
    console.log(JSON.stringify(await inspectKeystore(path), null, 2));
    return;
  }
  const password = readPassword(passwordFd);
  let signer;
  try {
    if (command === "create") {
      await mkdir(dirname(path), { recursive: true, mode: 0o700 });
      console.log(JSON.stringify(await createKeystore(path, password), null, 2));
      return;
    }
    signer = await readKeystore(path, password);
    console.log(JSON.stringify({ suite: signer.suite, publicKey: signer.publicKey, publicKeyHash: signer.publicKeyHash, keyHash: signer.keyHash, authenticated: true }, null, 2));
  } finally {
    password.fill(0);
    signer?.destroy();
  }
}

main().catch((error) => { console.error(error.message); process.exitCode = 1; });
