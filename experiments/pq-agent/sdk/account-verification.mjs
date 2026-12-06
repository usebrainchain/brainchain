import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { Interface, ZeroAddress, getAddress, getBytes, hexlify, isHexString, keccak256, zeroPadValue } from "ethers";
import { expandKey } from "./signer.mjs";

const ROOT = new URL("../", import.meta.url);
const CHAIN_ID = "274630";
const HELPER_HASH = "0x4afb4435879cdf8e50474c7aab2bc3a679caed432550ad6dba64f509309a817b";
const CORE_REVISION = "9a056ff7e27f1a416cb7634b5e0da244d6c1e87a";
const VERIFIER_REVISION = "ccdc874beed00253e5ed7818c0c4d40fb3989ccc";
const PROFILE = Object.freeze({ version: "0.8.30+commit.73712a01", evm: "cancun", viaIR: true, optimizerRuns: 1000000 });
const views = new Interface([
  "function f1600Helper() view returns (address)",
  "function verifier() view returns (address)",
  "function verifierCodeHash() view returns (bytes32)",
  "function board() view returns (address)",
  "function token() view returns (address)",
  "function ownerKeyHash() view returns (bytes32)",
  "function ownerNonce() view returns (uint256)",
]);

function immutableNames(node, names) {
  if (!node || typeof node !== "object") return;
  if (node.nodeType === "VariableDeclaration" && node.mutability === "immutable") {
    const previous = names.get(String(node.id));
    assert(!previous || previous === node.name, "Conflicting compiler immutable declarations");
    names.set(String(node.id), node.name);
  }
  for (const child of Object.values(node)) {
    if (Array.isArray(child)) child.forEach((value) => immutableNames(value, names));
    else if (child && typeof child === "object") immutableNames(child, names);
  }
}

export function expectedRuntime(compiled, values, extraAsts = []) {
  const runtime = compiled.deployedBytecode;
  assert(runtime && isHexString(runtime.object) && runtime.object !== "0x", "Missing local runtime bytecode");
  assert.deepEqual(runtime.linkReferences, {}, "Linked libraries are not supported by this account profile");
  const names = new Map();
  for (const ast of [compiled.ast, ...(compiled.asts || []), ...extraAsts]) immutableNames(ast, names);
  const bytes = getBytes(runtime.object);
  const written = new Set();
  const used = new Set();
  for (const [id, positions] of Object.entries(runtime.immutableReferences || {})) {
    const name = names.get(id);
    assert(name && Object.hasOwn(values, name), "Missing compiler AST or expected immutable value; rebuild with ast=true");
    assert(!used.has(name), "Duplicate immutable declaration name");
    used.add(name);
    assert(isHexString(values[name], 20) || isHexString(values[name], 32), `Invalid expected immutable: ${name}`);
    const word = getBytes(zeroPadValue(values[name], 32));
    assert(Array.isArray(positions) && positions.length > 0, "Empty compiler immutable references");
    for (const { start, length } of positions) {
      assert(Number.isSafeInteger(start) && start >= 0 && length === 32 && start + length <= bytes.length, "Invalid compiler immutable range");
      for (let offset = start; offset < start + length; offset++) {
        assert(!written.has(offset) && bytes[offset] === 0, "Overlapping or nonzero compiler immutable placeholder");
        written.add(offset);
      }
      bytes.set(word, start);
    }
  }
  assert.deepEqual([...used].sort(), Object.keys(values).sort(), "Unexpected immutable values for the local runtime");
  return hexlify(bytes);
}

export function expectedVerifierRuntime(compiled, helper, baseAst) {
  return expectedRuntime(compiled, { f1600Helper: getAddress(helper) }, baseAst ? [baseAst] : []);
}

export function expectedAccountRuntime(compiled, values) {
  return expectedRuntime(compiled, {
    verifier: getAddress(values.verifier),
    verifierCodeHash: values.verifierCodeHash,
    board: getAddress(values.board),
    token: getAddress(values.token),
    ownerKeyHash: values.ownerKeyHash,
  });
}

function validateArtifact(compiled, name) {
  const { compiler, settings } = compiled.metadata || {};
  assert.deepEqual({
    version: compiler?.version, evm: settings?.evmVersion, viaIR: settings?.viaIR,
    optimizerRuns: settings?.optimizer?.enabled === true ? settings.optimizer.runs : undefined,
  }, PROFILE, `Unexpected ${name} compiler profile`);
  assert.deepEqual(settings.compilationTarget, { [`src/${name}.sol`]: name }, `Unexpected ${name} compilation target`);
  assert.deepEqual(settings.optimizer, { enabled: true, runs: 1000000 }, `Unexpected ${name} optimizer settings`);
  assert(isHexString(compiled.bytecode?.object) && compiled.bytecode.object !== "0x", `Missing ${name} creation bytecode`);
  assert.deepEqual(compiled.bytecode.linkReferences, {}, "Linked creation bytecode is not supported");
}

export async function loadVerificationArtifacts() {
  const load = async (name) => JSON.parse(await readFile(new URL(`out/${name}.sol/${name}.json`, ROOT), "utf8"));
  const [account, verifier, base] = await Promise.all([load("PQAgentAccount"), load("PQVerifier"), load("ZKNOX_dilithium65")]);
  for (const [name, compiled] of [["PQAgentAccount", account], ["PQVerifier", verifier]]) {
    validateArtifact(compiled, name);
    const sources = Object.entries(compiled.metadata.sources || {});
    assert(sources.length > 0, `Missing ${name} source hashes`);
    for (const [path, source] of sources) {
      assert(!path.startsWith("/") && !path.split("/").includes(".."), "Compiler source path escapes the prototype");
      const local = new URL(path, ROOT);
      assert(fileURLToPath(local).startsWith(fileURLToPath(ROOT)), "Compiler source path escapes the prototype");
      assert.equal(keccak256(await readFile(local)), source.keccak256, `Local source differs from the ${name} artifact: ${path}`);
    }
  }
  assert(base.ast, "Missing verifier base AST; rebuild with ast=true");
  return { account, verifier: { ...verifier, asts: [base.ast] } };
}

function address(value, label) {
  const result = getAddress(value);
  assert.notEqual(result, ZeroAddress, `Zero ${label} address`);
  return result;
}

function hash(value, label) {
  assert(isHexString(value, 32), `Invalid ${label} hash`);
  return value.toLowerCase();
}

function quantity(value, label) {
  assert(typeof value === "string" && /^0x(?:0|[1-9a-f][0-9a-f]*)$/i.test(value), `Invalid RPC ${label}`);
  return BigInt(value).toString();
}

export async function verifyAccount(provider, manifest, suppliedArtifacts) {
  assert.equal(String(manifest?.chainId), CHAIN_ID, "Manifest is not for BrainChain testnet");
  const artifacts = suppliedArtifacts || await loadVerificationArtifacts();
  validateArtifact(artifacts.account, "PQAgentAccount");
  validateArtifact(artifacts.verifier, "PQVerifier");
  const context = {
    chainId: CHAIN_ID,
    account: address(manifest.account?.address, "account"),
    board: address(manifest.board, "board"),
    token: address(manifest.token, "token"),
  };
  const helper = address(manifest.helper?.address, "helper");
  const verifier = address(manifest.verifier?.address, "verifier");
  assert.equal(new Set([context.account, context.board, context.token, helper, verifier]).size, 5, "Deployment addresses must be distinct");
  const ownerKeyHash = keccak256(expandKey(manifest.owner?.publicKey));
  assert.equal(hash(manifest.owner?.publicKeyHash, "owner public key"), keccak256(manifest.owner.publicKey), "Owner public-key binding differs");
  assert.equal(hash(manifest.owner?.expandedKeyHash, "owner expanded key"), ownerKeyHash, "Owner expanded-key binding differs");
  assert.equal(hash(manifest.helper?.runtimeCodeHash, "helper runtime"), HELPER_HASH, "Manifest helper is outside the pinned profile");
  if (manifest.helperRuntimeCodeHash !== undefined) assert.equal(hash(manifest.helperRuntimeCodeHash, "helper runtime"), HELPER_HASH);
  if (manifest.compiler !== undefined) assert.deepEqual(manifest.compiler, PROFILE, "Manifest compiler differs from local artifacts");
  if (manifest.coreSource !== undefined) assert.equal(manifest.coreSource.revision, CORE_REVISION, "Unexpected core source revision");
  if (manifest.verifierSource !== undefined) assert.equal(manifest.verifierSource.revision, VERIFIER_REVISION, "Unexpected verifier source revision");
  const creationCodeHashes = {
    account: keccak256(artifacts.account.bytecode.object),
    verifier: keccak256(artifacts.verifier.bytecode.object),
  };
  for (const name of ["account", "verifier"]) {
    assert.equal(hash(manifest[name].creationCodeHash, `${name} creation`), creationCodeHashes[name], `${name} creation bytecode differs from local build`);
    if (manifest.creationCodeHashes) assert.equal(hash(manifest.creationCodeHashes[name], `${name} plan creation`), creationCodeHashes[name]);
  }
  const expectedVerifier = expectedVerifierRuntime(artifacts.verifier, helper);
  const expectedVerifierHash = keccak256(expectedVerifier);
  const expectedAccount = expectedAccountRuntime(artifacts.account, { ...context, verifier, verifierCodeHash: expectedVerifierHash, ownerKeyHash });
  const verifierInterface = new Interface(artifacts.verifier.abi);
  const signatureInterface = verifierInterface.getFunction("verify(bytes,bytes32,bytes)");
  assert(signatureInterface && signatureInterface.selector === keccak256(Buffer.from("verify(bytes,bytes32,bytes)")).slice(0, 10), "Missing verifier signature interface");
  assert.equal(signatureInterface.stateMutability, "view", "Unexpected verifier signature mutability");
  assert.deepEqual(signatureInterface.outputs.map((output) => output.type), ["bytes4"], "Unexpected verifier signature result");
  assert.deepEqual(verifierInterface.deploy.inputs.map((input) => input.type), ["address"], "Unexpected verifier constructor");
  assert.equal(quantity(await provider.send("eth_chainId", []), "chain ID"), CHAIN_ID, "RPC is not BrainChain testnet");
  const latest = await provider.send("eth_getBlockByNumber", ["latest", false]);
  assert(latest, "RPC returned no canonical block");
  const block = {
    number: quantity(latest.number, "block number"), hash: hash(latest.hash, "block"),
    timestamp: quantity(latest.timestamp, "block timestamp"),
  };
  const blockTag = Object.freeze({ blockHash: block.hash, requireCanonical: true });
  const codeAddresses = { helper, verifier, account: context.account, board: context.board, token: context.token };
  const codeEntries = await Promise.all(Object.entries(codeAddresses).map(async ([name, target]) => {
    const code = await provider.send("eth_getCode", [target, blockTag]);
    assert(isHexString(code) && code !== "0x", `${name} has no runtime code at the pinned block`);
    return [name, code.toLowerCase()];
  }));
  const code = Object.fromEntries(codeEntries);
  const codeHashes = Object.fromEntries(codeEntries.map(([name, value]) => [name, keccak256(value)]));
  assert.equal(codeHashes.helper, HELPER_HASH, "Deployed Keccak helper differs from the pinned runtime");
  assert(code.verifier === expectedVerifier, "Deployed verifier differs from reconstructed local runtime");
  assert(code.account === expectedAccount, "Deployed account differs from reconstructed local runtime");
  for (const name of ["account", "verifier"]) {
    assert.equal(hash(manifest[name].runtimeCodeHash, `${name} runtime`), codeHashes[name], `${name} manifest runtime hash differs`);
  }
  for (const name of ["board", "token"]) {
    if (manifest[`${name}RuntimeCodeHash`] !== undefined) {
      assert.equal(hash(manifest[`${name}RuntimeCodeHash`], `${name} runtime`), codeHashes[name], `${name} observed runtime pin differs`);
    }
  }
  const view = async (target, method) => {
    const result = await provider.send("eth_call", [{ to: target, data: views.encodeFunctionData(method) }, blockTag]);
    assert(isHexString(result, 32), `Invalid ${method} RPC result`);
    return views.decodeFunctionResult(method, result)[0];
  };
  const [boundHelper, boundVerifier, boundVerifierHash, board, token, root, boardToken, ownerNonce] = await Promise.all([
    view(verifier, "f1600Helper"), view(context.account, "verifier"), view(context.account, "verifierCodeHash"),
    view(context.account, "board"), view(context.account, "token"), view(context.account, "ownerKeyHash"),
    view(context.board, "token"), view(context.account, "ownerNonce"),
  ]);
  assert.equal(getAddress(boundHelper), helper, "Verifier helper binding differs");
  assert.equal(getAddress(boundVerifier), verifier, "Account verifier binding differs");
  assert.equal(boundVerifierHash, codeHashes.verifier, "Account verifier code hash differs");
  assert.equal(getAddress(board), context.board, "Account board binding differs");
  assert.equal(getAddress(token), context.token, "Account token binding differs");
  assert.equal(root, ownerKeyHash, "Account root key differs");
  assert.equal(getAddress(boardToken), context.token, "TaskBoard token differs from the account");
  const [canonical, chain] = await Promise.all([
    provider.send("eth_getBlockByNumber", [latest.number, false]), provider.send("eth_chainId", []),
  ]);
  assert(canonical && hash(canonical.hash, "canonical block") === block.hash
    && quantity(canonical.number, "canonical block number") === block.number, "Pinned block was reorganized; repeat verification");
  assert.equal(quantity(chain, "chain ID"), CHAIN_ID, "RPC chain changed during verification");
  return {
    context, ownerKeyHash, ownerPublicKeyHash: keccak256(manifest.owner.publicKey), ownerNonce: ownerNonce.toString(),
    block, blockTag, codeHashes, creationCodeHashes,
    limitations: [
      "RPC observations at one canonical block, not proof of finality or an independent security audit.",
      "Board and token code are observed, not authenticated against independent source builds; their administration remains outside the PQ account boundary.",
      "Parent-chain security and the opaque Keccak helper provenance remain external assumptions.",
    ],
  };
}
