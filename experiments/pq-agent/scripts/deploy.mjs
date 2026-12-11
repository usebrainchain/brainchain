import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { realpathSync } from "node:fs";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { Contract, ContractFactory, JsonRpcProvider, Wallet, concat, getAddress, keccak256, toBeHex, toUtf8Bytes } from "ethers";
import { expandKey } from "../sdk/signer.mjs";
import { readJson } from "./input.mjs";
import { assertSourceUnchanged, sourceRecord } from "../sdk/provenance.mjs";
import { expectedAccountRuntime, expectedVerifierRuntime, loadVerificationArtifacts, verifyAccount } from "../sdk/account-verification.mjs";
import { withDeploymentJournal } from "../sdk/deployment-journal.mjs";
import { readRelayer } from "../sdk/relayer.mjs";
import { TESTNET_LIMITS } from "../sdk/relay.mjs";

export const ROOT = fileURLToPath(new URL("../", import.meta.url));
export const CHAIN_ID = 274630n;
export const CORE_REVISION = "9a056ff7e27f1a416cb7634b5e0da244d6c1e87a";
export const HELPER_HASH = "0x4afb4435879cdf8e50474c7aab2bc3a679caed432550ad6dba64f509309a817b";

export function build() {
  execFileSync("forge", ["build"], { cwd: ROOT, stdio: "inherit" });
}

export async function writeReport(name, report) {
  const directory = new URL("../reports/", import.meta.url);
  await mkdir(directory, { recursive: true });
  await writeFile(new URL(name, directory), JSON.stringify(report, (_, value) => typeof value === "bigint" ? value.toString() : value, 2) + "\n");
}

export async function artifact(name, source = name) {
  return JSON.parse(await readFile(new URL(`../out/${source}.sol/${name}.json`, import.meta.url), "utf8"));
}

export function compilerProfile(compiled) {
  const { compiler, settings } = compiled.metadata;
  assert.equal(compiler.version, "0.8.30+commit.73712a01", "Unexpected Solidity compiler");
  assert.equal(settings.evmVersion, "cancun", "Unexpected EVM target");
  assert.equal(settings.viaIR, true, "IR compilation is required");
  assert.deepEqual(settings.optimizer, { enabled: true, runs: 1000000 }, "Unexpected optimizer settings");
  return { version: compiler.version, evm: settings.evmVersion, viaIR: settings.viaIR, optimizerRuns: settings.optimizer.runs };
}

export async function deployContract(name, args, signer, source = name) {
  const compiled = await artifact(name, source);
  compilerProfile(compiled);
  const contract = await new ContractFactory(compiled.abi, compiled.bytecode.object, signer).deploy(...args, { chainId: CHAIN_ID });
  const receipt = await contract.deploymentTransaction().wait();
  assert.equal(receipt.status, 1, `${name} deployment failed`);
  const address = await contract.getAddress();
  const code = await signer.provider.getCode(address);
  assert.notEqual(code, "0x", `${name} has no runtime code`);
  return {
    contract,
    manifest: {
      name, address, transactionHash: receipt.hash, gasUsed: receipt.gasUsed.toString(),
      creationCodeHash: keccak256(compiled.bytecode.object), runtimeCodeHash: keccak256(code),
    },
  };
}

export async function deployStack(signer, boardAddress, ownerPublicKey) {
  assert.equal(BigInt(await signer.provider.send("eth_chainId", [])), CHAIN_ID, "Only Brainchain testnet chain ID is allowed");
  const ownerKeyHash = keccak256(expandKey(ownerPublicKey));
  const runtime = "0x" + (await readFile(new URL("../lib/ethdilithium/test/f1600_170.hex", import.meta.url), "utf8")).trim();
  assert.equal(keccak256(runtime), HELPER_HASH, "Unexpected Keccak helper runtime");
  const init = concat(["0x61", toBeHex((runtime.length - 2) / 2, 2), "0x8061000b5f395ff3", runtime]);
  const helperTransaction = await signer.sendTransaction({ data: init, chainId: CHAIN_ID });
  const helperReceipt = await helperTransaction.wait();
  assert.equal(helperReceipt.status, 1);
  const helperAddress = helperReceipt.contractAddress;
  assert.equal(keccak256(await signer.provider.getCode(helperAddress)), HELPER_HASH);

  const verifier = await deployContract("PQVerifier", [helperAddress], signer);
  const account = await deployContract("PQAgentAccount", [verifier.manifest.address, boardAddress, ownerKeyHash], signer);
  assert.equal(getAddress(await account.contract.verifier()), getAddress(verifier.manifest.address));
  assert.equal(await account.contract.verifierCodeHash(), verifier.manifest.runtimeCodeHash);
  assert.equal(await account.contract.ownerKeyHash(), ownerKeyHash);
  assert.equal(getAddress(await account.contract.board()), getAddress(boardAddress));
  return {
    account: account.contract,
    verifier: verifier.contract,
    manifest: {
      chainId: CHAIN_ID.toString(), board: getAddress(boardAddress), token: await account.contract.token(),
      owner: { publicKey: ownerPublicKey, publicKeyHash: keccak256(ownerPublicKey), expandedKeyHash: ownerKeyHash },
      helper: { address: helperAddress, runtimeCodeHash: HELPER_HASH, transactionHash: helperReceipt.hash, gasUsed: helperReceipt.gasUsed.toString() },
      verifier: verifier.manifest, account: account.manifest,
    },
  };
}

export async function deployJournaledStack(signer, plan, journalPath) {
  const { account: accountArtifact, verifier: verifierArtifact } = await loadVerificationArtifacts();
  assert.equal(String(plan.chainId), CHAIN_ID.toString());
  assert.deepEqual(plan.compiler, compilerProfile(accountArtifact));
  assert.deepEqual(plan.compiler, compilerProfile(verifierArtifact));
  assert.equal(plan.creationCodeHashes.account, keccak256(accountArtifact.bytecode.object));
  assert.equal(plan.creationCodeHashes.verifier, keccak256(verifierArtifact.bytecode.object));
  assert.equal(plan.helperRuntimeCodeHash, HELPER_HASH);
  assert.equal(plan.owner.publicKeyHash, keccak256(plan.owner.publicKey));
  const ownerKeyHash = keccak256(expandKey(plan.owner.publicKey));
  assert.equal(ownerKeyHash, plan.owner.expandedKeyHash);
  await assertSourceUnchanged(plan.prototypeSource);
  const identity = {
    chainId: CHAIN_ID.toString(), relayer: await signer.getAddress(), ownerKeyHash,
    board: getAddress(plan.board), token: getAddress(plan.token), sourceHash: plan.prototypeSource.sha256,
    sourceRevision: plan.prototypeSource.revision,
    profileHash: keccak256(toUtf8Bytes(JSON.stringify({ board: plan.board, token: plan.token, ownerKeyHash, compiler: plan.compiler, creationCodeHashes: plan.creationCodeHashes, helper: HELPER_HASH, limits: TESTNET_LIMITS }))),
  };
  return withDeploymentJournal(journalPath, identity, async (journal) => {
    const runtime = "0x" + (await readFile(new URL("../lib/ethdilithium/test/f1600_170.hex", import.meta.url), "utf8")).trim();
    assert.equal(keccak256(runtime), HELPER_HASH);
    const init = concat(["0x61", toBeHex((runtime.length - 2) / 2, 2), "0x8061000b5f395ff3", runtime]);
    const helper = await journal.deploy({ name: "helper", signer, data: init, expectedRuntimeHash: HELPER_HASH, limits: TESTNET_LIMITS });
    const verifierRuntime = expectedVerifierRuntime(verifierArtifact, helper.address);
    const verifierInit = await new ContractFactory(verifierArtifact.abi, verifierArtifact.bytecode.object).getDeployTransaction(helper.address);
    const verifierStage = await journal.deploy({ name: "verifier", signer, data: verifierInit.data, expectedRuntimeHash: keccak256(verifierRuntime), limits: TESTNET_LIMITS });
    const verifier = { ...verifierStage, initCodeHash: verifierStage.creationCodeHash, creationCodeHash: keccak256(verifierArtifact.bytecode.object) };
    const accountRuntime = expectedAccountRuntime(accountArtifact, { verifier: verifier.address, verifierCodeHash: verifier.runtimeCodeHash, board: plan.board, token: plan.token, ownerKeyHash });
    const accountInit = await new ContractFactory(accountArtifact.abi, accountArtifact.bytecode.object).getDeployTransaction(verifier.address, plan.board, ownerKeyHash);
    const accountStage = await journal.deploy({ name: "account", signer, data: accountInit.data, expectedRuntimeHash: keccak256(accountRuntime), limits: TESTNET_LIMITS });
    const account = { ...accountStage, initCodeHash: accountStage.creationCodeHash, creationCodeHash: keccak256(accountArtifact.bytecode.object) };
    const manifest = { ...plan, mode: "sent", helper, verifier, account, relayer: identity.relayer, recordedAt: new Date().toISOString() };
    const verification = await verifyAccount(signer.provider, manifest);
    return { account: new Contract(account.address, accountArtifact.abi, signer), manifest: { ...manifest, verification } };
  });
}

async function main() {
  const { values } = parseArgs({ options: {
    send: { type: "boolean", default: false }, owner: { type: "string" }, journal: { type: "string" },
    "relayer-keystore": { type: "string" }, "relayer-password-file": { type: "string" },
  } });
  const send = values.send;
  if (values.owner && process.env.OWNER_PUBLIC_KEY) throw new Error("Use either --owner or OWNER_PUBLIC_KEY, not both");
  const ownerIdentity = values.owner ? await readJson(values.owner) : undefined;
  if (ownerIdentity?.format === "brainchain.pq-keystore.v1") throw new Error("--owner accepts public identity JSON, not a keystore; unlock with key.mjs check first");
  const ownerPublicKey = values.owner ? ownerIdentity?.publicKey : process.env.OWNER_PUBLIC_KEY;
  if (!ownerPublicKey) throw new Error("Supply --owner with the public identity JSON from key.mjs check, or set OWNER_PUBLIC_KEY; never supply an encrypted or private key file");
  const ownerKeyHash = keccak256(expandKey(ownerPublicKey));
  if (ownerIdentity) {
    assert.equal(ownerIdentity.suite, "ML-DSA-65", "Unexpected owner signature suite");
    assert.equal(ownerIdentity.publicKeyHash, keccak256(ownerPublicKey), "Owner public-key hash mismatch");
    assert.equal(ownerIdentity.keyHash, ownerKeyHash, "Owner expanded-key hash mismatch");
    assert.equal(ownerIdentity.authenticated, true, "Export the identity through key.mjs check, which verifies that the encrypted seed matches");
  }
  const prototypeSource = await sourceRecord();
  build();
  execFileSync(process.execPath, ["scripts/check-upstream.mjs"], { cwd: ROOT, stdio: "inherit" });
  await assertSourceUnchanged(prototypeSource);
  const deployment = JSON.parse(await readFile(new URL("../lib/brainchain/deployments/testnet.json", import.meta.url), "utf8"));
  assert.equal(BigInt(deployment.chainId), CHAIN_ID);
  const verifierArtifact = await artifact("PQVerifier");
  const accountArtifact = await artifact("PQAgentAccount");
  const compiler = compilerProfile(verifierArtifact);
  assert.deepEqual(compilerProfile(accountArtifact), compiler);
  const plan = {
    mode: "dry-run", chainId: CHAIN_ID.toString(), board: deployment.contracts.TaskBoard, token: deployment.contracts.TestUSDG,
    owner: { publicKey: ownerPublicKey, publicKeyHash: keccak256(ownerPublicKey), expandedKeyHash: ownerKeyHash },
    verifierSource: { repository: "https://github.com/ZKNoxHQ/ETHDILITHIUM", revision: "ccdc874beed00253e5ed7818c0c4d40fb3989ccc" },
    coreSource: { repository: "https://github.com/usebrainchain/brainchain", revision: CORE_REVISION },
    prototypeSource,
    compiler,
    helperRuntimeCodeHash: HELPER_HASH,
    creationCodeHashes: {
      verifier: keccak256(verifierArtifact.bytecode.object),
      account: keccak256(accountArtifact.bytecode.object),
    },
    limitations: ["Unaudited testnet prototype", "Classical parent-chain and TaskBoard authority remain", "Keccak helper core lacks its original source generator"],
  };
  await writeReport("deployment-plan.json", plan);
  if (!send) {
    console.log("Dry run complete: reports/deployment-plan.json. No RPC calls or transactions were sent.");
    return;
  }

  if (!values.journal) throw new Error("--send requires --journal for durable transaction recovery");
  const provider = new JsonRpcProvider(process.env.RPC_URL || deployment.rpc);
  try {
    assert.equal(BigInt(await provider.send("eth_chainId", [])), CHAIN_ID, "Refusing to send outside Brainchain testnet");
    assert.notEqual(await provider.getCode(plan.board), "0x", "Configured TaskBoard is not deployed");
    const board = new Contract(plan.board, ["function token() view returns (address)"], provider);
    assert.equal(getAddress(await board.token()), getAddress(plan.token), "TaskBoard token differs from the pinned testnet manifest");
    let wallet;
    if (values["relayer-keystore"] || values["relayer-password-file"]) {
      if (!values["relayer-keystore"] || !values["relayer-password-file"] || process.env.RELAYER_PRIVATE_KEY) throw new Error("Supply both relayer file options, without RELAYER_PRIVATE_KEY");
      wallet = await readRelayer(values["relayer-keystore"], values["relayer-password-file"]);
    } else {
      const secret = process.env.RELAYER_PRIVATE_KEY;
      if (!secret || !/^0x[0-9a-fA-F]{64}$/.test(secret)) throw new Error("--send requires relayer keystore/password files or RELAYER_PRIVATE_KEY");
      try { wallet = new Wallet(secret); } catch { throw new Error("RELAYER_PRIVATE_KEY is not a valid signing key"); }
    }
    await assertSourceUnchanged(prototypeSource);
    const result = await deployJournaledStack(wallet.connect(provider), plan, values.journal);
    await writeReport("deployment.json", result.manifest);
    console.log(`Testnet account deployed: ${result.manifest.account.address}. Manifest: reports/deployment.json`);
  } finally {
    provider.destroy();
  }
}

if (process.argv[1] && realpathSync(fileURLToPath(import.meta.url)) === realpathSync(process.argv[1])) {
  main().catch((error) => { console.error(error.shortMessage || error.message); process.exitCode = 1; });
}
