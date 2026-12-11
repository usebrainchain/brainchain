import { getAddress, toQuantity } from "ethers";
import { verifyAccount } from "./account-verification.mjs";
import { verifyIntent } from "./requests.mjs";

export const TESTNET_LIMITS = Object.freeze({ maxGasLimit: "12000000", maxFeePerGas: "1000000000", maxTotalCost: "5000000000000000" });

export async function inspectRelay(provider, envelope, trusted, manifest) {
  const transaction = verifyIntent(envelope, trusted, 0);
  const verified = await verifyAccount(provider, manifest);
  for (const field of ["account", "board", "token"]) {
    if (getAddress(trusted[field]) !== verified.context[field]) throw new Error(`Deployed ${field} differs from trusted context`);
  }
  if (trusted.chainId !== verified.context.chainId || trusted.ownerKeyHash.toLowerCase() !== verified.ownerKeyHash.toLowerCase()) {
    throw new Error("Deployed chain or root identity differs from trusted context");
  }
  return { transaction, verified };
}

export async function prepareRelay(provider, envelope, trusted, manifest, relayerAddress) {
  verifyIntent(envelope, trusted);
  const { transaction, verified } = await inspectRelay(provider, envelope, trusted, manifest);
  const call = { from: getAddress(relayerAddress), to: transaction.to, value: "0x0", data: transaction.data };
  let result, estimate;
  try {
    result = await provider.send("eth_call", [call, verified.blockTag]);
    estimate = BigInt(await provider.send("eth_estimateGas", [call, toQuantity(BigInt(verified.block.number))]));
  } catch {
    throw new Error("The account rejected the intent simulation or the RPC could not estimate it");
  }
  if (estimate <= 0n || estimate > BigInt(TESTNET_LIMITS.maxGasLimit)) throw new Error("Intent gas estimate exceeds the testnet transaction cap");
  const canonical = await provider.send("eth_getBlockByNumber", [toQuantity(BigInt(verified.block.number)), false]);
  if (canonical?.hash?.toLowerCase() !== verified.block.hash.toLowerCase()) throw new Error("Simulation block changed; prepare again");
  return {
    version: "brainchain.pq-relay-plan.v1", mode: "dry-run", action: envelope.request.action, digest: envelope.digest,
    transaction, relayer: call.from, block: verified.block, codeHashes: verified.codeHashes,
    simulation: { result, gasEstimate: estimate.toString() }, limits: TESTNET_LIMITS,
    limitations: [...verified.limitations, "Simulation is not inclusion; nonce, policy, balance and fees can change before mining."],
  };
}
