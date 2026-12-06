import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { Interface, getAddress, id, keccak256, toQuantity } from "ethers";
import { createSigner } from "../sdk/signer.mjs";
import { expectedAccountRuntime, expectedRuntime, expectedVerifierRuntime, loadVerificationArtifacts, verifyAccount } from "../sdk/account-verification.mjs";

const artifacts = await loadVerificationArtifacts();
const helperCode = "0x" + (await readFile(new URL("../lib/ethdilithium/test/f1600_170.hex", import.meta.url), "utf8")).trim();
const views = new Interface([
  "function f1600Helper() view returns (address)",
  "function verifier() view returns (address)",
  "function verifierCodeHash() view returns (bytes32)",
  "function board() view returns (address)",
  "function token() view returns (address)",
  "function ownerKeyHash() view returns (bytes32)",
  "function ownerNonce() view returns (uint256)",
]);

function fixture() {
  const owner = createSigner(new Uint8Array(32).fill(54));
  const addresses = Object.fromEntries(["helper", "verifier", "account", "board", "token"].map((name, i) => [name, getAddress("0x" + String(i + 1).padStart(40, "0"))]));
  const verifierCode = expectedVerifierRuntime(artifacts.verifier, addresses.helper);
  const accountCode = expectedAccountRuntime(artifacts.account, {
    ...addresses, verifierCodeHash: keccak256(verifierCode), ownerKeyHash: owner.keyHash,
  });
  const code = new Map([
    [addresses.helper, helperCode], [addresses.verifier, verifierCode], [addresses.account, accountCode],
    [addresses.board, "0x60006000f3"], [addresses.token, "0x60016000f3"],
  ]);
  const manifest = {
    chainId: "274630", board: addresses.board, token: addresses.token,
    owner: { publicKey: owner.publicKey, publicKeyHash: owner.publicKeyHash, expandedKeyHash: owner.keyHash },
    helper: { address: addresses.helper, runtimeCodeHash: keccak256(helperCode) },
    verifier: { address: addresses.verifier, creationCodeHash: keccak256(artifacts.verifier.bytecode.object), runtimeCodeHash: keccak256(verifierCode) },
    account: { address: addresses.account, creationCodeHash: keccak256(artifacts.account.bytecode.object), runtimeCodeHash: keccak256(accountCode) },
  };
  owner.destroy();
  const results = new Map([
    [`${addresses.verifier}:f1600Helper`, addresses.helper],
    [`${addresses.account}:verifier`, addresses.verifier],
    [`${addresses.account}:verifierCodeHash`, keccak256(verifierCode)],
    [`${addresses.account}:board`, addresses.board],
    [`${addresses.account}:token`, addresses.token],
    [`${addresses.account}:ownerKeyHash`, manifest.owner.expandedKeyHash],
    [`${addresses.account}:ownerNonce`, 3n],
    [`${addresses.board}:token`, addresses.token],
  ]);
  const block = { number: "0x2a", hash: id("canonical block"), timestamp: "0x6b345100" };
  const queries = [];
  const state = { chainId: toQuantity(274630), canonicalHash: block.hash };
  const provider = {
    async send(method, params) {
      queries.push({ method, params });
      if (method === "eth_chainId") return state.chainId;
      if (method === "eth_getBlockByNumber") {
        return { ...block, hash: params[0] === "latest" ? block.hash : state.canonicalHash };
      }
      assert.deepEqual(params.at(-1), { blockHash: block.hash, requireCanonical: true });
      if (method === "eth_getCode") return code.get(getAddress(params[0])) || "0x";
      if (method === "eth_call") {
        const method = views.getFunction(params[0].data).name;
        const value = results.get(`${getAddress(params[0].to)}:${method}`);
        assert(value !== undefined, `Unexpected getter: ${method}`);
        return views.encodeFunctionResult(method, [value]);
      }
      throw new Error(`Unexpected RPC method: ${method}`);
    },
  };
  return { provider, manifest, addresses, block, queries, state, code, results };
}

test("verification reconstructs local runtime and pins every state read to one canonical block hash", async () => {
  const f = fixture();
  const snapshot = await verifyAccount(f.provider, f.manifest, artifacts);
  assert.deepEqual(snapshot.context, { chainId: "274630", account: f.addresses.account, board: f.addresses.board, token: f.addresses.token });
  assert.equal(snapshot.ownerKeyHash, f.manifest.owner.expandedKeyHash);
  assert.equal(snapshot.ownerNonce, "3");
  assert.equal(snapshot.block.hash, f.block.hash);
  assert.equal(snapshot.block.number, "42");
  assert.equal(snapshot.codeHashes.account, f.manifest.account.runtimeCodeHash);
  assert(snapshot.limitations.some((line) => line.includes("not authenticated")));
  assert.equal(f.queries.filter(({ method }) => method === "eth_getCode").length, 5);
  assert.equal(f.queries.filter(({ method }) => method === "eth_call").length, 8);
  assert(f.queries.every(({ method }) => !method.includes("sendTransaction") && !method.includes("sendRaw")));
});

test("an arbitrary verifier cannot become trusted by supplying its own runtime hash and matching getters", async () => {
  const f = fixture();
  const substituted = "0x600160005260206000f3";
  f.code.set(f.addresses.verifier, substituted);
  f.manifest.verifier.runtimeCodeHash = keccak256(substituted);
  f.results.set(`${f.addresses.account}:verifierCodeHash`, keccak256(substituted));
  f.code.set(f.addresses.account, expectedAccountRuntime(artifacts.account, {
    ...f.addresses, verifierCodeHash: keccak256(substituted), ownerKeyHash: f.manifest.owner.expandedKeyHash,
  }));
  f.manifest.account.runtimeCodeHash = keccak256(f.code.get(f.addresses.account));
  await assert.rejects(verifyAccount(f.provider, f.manifest, artifacts), /verifier differs from reconstructed/);
});

test("changed account instructions fail even when the manifest hash matches the changed code", async () => {
  const f = fixture();
  const original = f.code.get(f.addresses.account);
  const changed = "0x00" + original.slice(4);
  assert.notEqual(changed, original);
  f.code.set(f.addresses.account, changed);
  f.manifest.account.runtimeCodeHash = keccak256(changed);
  await assert.rejects(verifyAccount(f.provider, f.manifest, artifacts), /account differs from reconstructed/);
});

test("runtime immutable substitutions for the root or verifier cannot hide behind matching public views", async () => {
  for (const replacement of [{ ownerKeyHash: id("attacker root") }, { verifier: "0x0000000000000000000000000000000000000066" }]) {
    const f = fixture();
    const runtime = expectedAccountRuntime(artifacts.account, {
      ...f.addresses, verifierCodeHash: f.manifest.verifier.runtimeCodeHash, ownerKeyHash: f.manifest.owner.expandedKeyHash,
      ...replacement,
    });
    f.code.set(f.addresses.account, runtime);
    f.manifest.account.runtimeCodeHash = keccak256(runtime);
    await assert.rejects(verifyAccount(f.provider, f.manifest, artifacts), /account differs from reconstructed/);
  }
});

test("missing token code, altered observed token pin and a different board token all fail", async () => {
  const missing = fixture();
  missing.code.delete(missing.addresses.token);
  await assert.rejects(verifyAccount(missing.provider, missing.manifest, artifacts), /token has no runtime code/);
  const changed = fixture();
  changed.manifest.tokenRuntimeCodeHash = keccak256(changed.code.get(changed.addresses.token));
  changed.code.set(changed.addresses.token, "0x60026000f3");
  await assert.rejects(verifyAccount(changed.provider, changed.manifest, artifacts), /token observed runtime pin differs/);
  const different = fixture();
  different.results.set(`${different.addresses.board}:token`, different.addresses.account);
  await assert.rejects(verifyAccount(different.provider, different.manifest, artifacts), /TaskBoard token differs/);
});

test("helper, root-identity, creation-code and source-profile bindings must agree", async () => {
  const mutations = [
    [(f) => f.code.set(f.addresses.helper, "0x6000"), /Keccak helper differs/],
    [(f) => { f.manifest.owner.expandedKeyHash = id("different root"); }, /expanded-key binding/],
    [(f) => { f.manifest.account.creationCodeHash = id("different build"); }, /creation bytecode/],
    [(f) => { f.manifest.verifierSource = { revision: "unreviewed" }; }, /source revision/],
    [(f) => { f.results.set(`${f.addresses.account}:ownerKeyHash`, id("false RPC view")); }, /Account root key/],
    [(f) => { f.results.set(`${f.addresses.verifier}:f1600Helper`, f.addresses.token); }, /helper binding/],
  ];
  for (const [mutate, error] of mutations) {
    const f = fixture();
    mutate(f);
    await assert.rejects(verifyAccount(f.provider, f.manifest, artifacts), error);
  }
});

test("wrong chains and reorganized blocks fail closed without falling back to latest state", async () => {
  const wrong = fixture();
  wrong.state.chainId = "0x1";
  await assert.rejects(verifyAccount(wrong.provider, wrong.manifest, artifacts), /RPC is not BrainChain testnet/);
  assert(!wrong.queries.some(({ method }) => method === "eth_getCode"));
  const reorg = fixture();
  reorg.state.canonicalHash = id("replacement block");
  await assert.rejects(verifyAccount(reorg.provider, reorg.manifest, artifacts), /reorganized/);
  const switched = fixture();
  const send = switched.provider.send.bind(switched.provider);
  let chainReads = 0;
  switched.provider.send = (method, params) => method === "eth_chainId" && ++chainReads > 1 ? "0x1" : send(method, params);
  await assert.rejects(verifyAccount(switched.provider, switched.manifest, artifacts), /chain changed/);
  const unsupported = fixture();
  const unsupportedSend = unsupported.provider.send.bind(unsupported.provider);
  unsupported.provider.send = async (method, params) => {
    if (method === "eth_getCode") throw new Error("blockHash queries unsupported");
    return unsupportedSend(method, params);
  };
  await assert.rejects(verifyAccount(unsupported.provider, unsupported.manifest, artifacts), /blockHash queries unsupported/);
});

test("runtime reconstruction rejects absent ASTs, extra bindings and corrupted immutable ranges", () => {
  const absent = { ...artifacts.account, ast: undefined };
  assert.throws(() => expectedAccountRuntime(absent, {
    verifier: "0x0000000000000000000000000000000000000001", verifierCodeHash: id("verifier"),
    board: "0x0000000000000000000000000000000000000002", token: "0x0000000000000000000000000000000000000003", ownerKeyHash: id("root"),
  }), /Missing compiler AST/);
  assert.throws(() => expectedRuntime(artifacts.verifier, { f1600Helper: "0x0000000000000000000000000000000000000001", unused: id("extra") }), /Unexpected immutable values/);
  const corrupted = structuredClone(artifacts.verifier);
  const key = Object.keys(corrupted.deployedBytecode.immutableReferences)[0];
  corrupted.deployedBytecode.immutableReferences[key][0].start = 0;
  assert.throws(() => expectedVerifierRuntime(corrupted, "0x0000000000000000000000000000000000000001"), /nonzero compiler immutable/);
});
