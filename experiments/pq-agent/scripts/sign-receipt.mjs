import { readKeystore } from "../sdk/keystore.mjs";
import { signReceipt } from "../sdk/receipts.mjs";
import { argumentsFor, readJson, readPassword, writeJson } from "./input.mjs";

async function main() {
  const { paths: [keyPath, inputPath, outputPath], passwordFd } = argumentsFor({ sign: 3 });
  const input = await readJson(inputPath);
  const fields = ["chainId", "account", "board", "taskId", "delegationId", "requestHash", "resultHash", "resultURI", "issuedAt"];
  if (!input || Array.isArray(input) || Object.keys(input).sort().join() !== fields.sort().join()) throw new Error("Unexpected receipt input fields");
  const password = readPassword(passwordFd);
  let signer;
  try {
    signer = await readKeystore(keyPath, password);
    const envelope = signReceipt(signer, input);
    await writeJson(outputPath, envelope);
    console.log(JSON.stringify({ signed: true, signerKeyHash: signer.publicKeyHash, broadcast: false }));
  } finally {
    password.fill(0);
    signer?.destroy();
  }
}

main().catch((error) => { console.error(error.message); process.exitCode = 1; });
