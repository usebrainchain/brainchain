import { readKeystore } from "../sdk/keystore.mjs";
import { prepareIntent, signIntent, verifyIntent } from "../sdk/requests.mjs";
import { argumentsFor, readJson, readPassword, writeJson } from "./input.mjs";

async function main() {
  const { command, paths, passwordFd, values } = argumentsFor({ review: 2, sign: 4, verify: 2 }, { "reviewed-digest": { type: "string" } });
  if (command !== "sign") {
    if (passwordFd !== undefined) throw new Error(`${command} does not unlock a key`);
    if (values["reviewed-digest"] !== undefined) throw new Error("--reviewed-digest applies only to signing");
    const input = await readJson(paths[0]);
    const trusted = await readJson(paths[1]);
    if (command === "verify") {
      const transaction = verifyIntent(input, trusted);
      console.log(JSON.stringify({ valid: true, chainId: transaction.chainId, account: transaction.to, action: input.request.action, digest: input.digest }, null, 2));
      return;
    }
    const { request, signerKeyHash, digest } = prepareIntent(input, trusted);
    console.log(JSON.stringify({ request, signerKeyHash, digest, amounts: "Raw token units; confirm token decimals independently.", state: "Offline review; nonce, balance, grant state and chain availability are not checked." }, null, 2));
    return;
  }
  const [keyPath, requestPath, contextPath, outputPath] = paths;
  const input = await readJson(requestPath);
  const trusted = await readJson(contextPath);
  const prepared = prepareIntent(input, trusted);
  if (values["reviewed-digest"] !== prepared.digest) throw new Error("Supply the exact --reviewed-digest from the reviewed request; changed requests must be reviewed again");
  const password = readPassword(passwordFd);
  let signer;
  try {
    signer = await readKeystore(keyPath, password);
    const envelope = signIntent(signer, input, trusted);
    await writeJson(outputPath, envelope);
    console.log(JSON.stringify({ signed: true, action: input.action, digest: envelope.digest, broadcast: false }));
  } finally {
    password.fill(0);
    signer?.destroy();
  }
}

main().catch((error) => { console.error(error.message); process.exitCode = 1; });
