import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile, readdir, readlink } from 'node:fs/promises';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { Interface, getBytes, hexlify, keccak256 } from 'ethers';
import solc from 'solc';

export const ROOT = dirname(fileURLToPath(import.meta.url));
export const PREFIX_RUNTIME_HASH = '0xc3d2ba9a5900381050cb5a2b635bdb593e1c6bd95c9c967c90bfcf58528e3e20';
export const VERIFIER_RUNTIME_HASH = '0xd2c675b38642340d04677c2860631f619f16b09f7675131886cb92967d3afa64';
export const hash = data => createHash('sha256').update(data).digest('hex');

async function tree(directory) {
  const paths = [];
  async function visit(path) {
    for (const entry of (await readdir(join(ROOT, path), { withFileTypes: true })).sort((a, b) => a.name.localeCompare(b.name))) {
      const next = join(path, entry.name);
      if (entry.isDirectory()) await visit(next);
      else { assert(entry.isFile(), 'Symlinks are not allowed in measured inputs'); paths.push(next); }
    }
  }
  await visit(directory);
  return paths;
}

export async function records(paths) {
  return Promise.all(paths.map(async path => {
    const bytes = await readFile(join(ROOT, path));
    return { path, bytes: bytes.length, sha256: hash(bytes) };
  }));
}

// Every top-level file and every source directory is measured. Reports, documentation (which quotes
// report hashes), the Lean proofs (checked against the build by lean/gen-code.mjs --check) and
// installed packages are not.
export async function sourceRecord() {
  const paths = [];
  for (const entry of await readdir(ROOT, { withFileTypes: true })) {
    if (entry.isFile() && (entry.name.endsWith('.log') || entry.name.endsWith('.md'))) continue;
    if (entry.isFile()) paths.push(entry.name);
    else assert(entry.isDirectory() && ['src', 'sdk', 'test', 'vendor', 'reference', 'lib', 'native', 'lean', 'reports', 'node_modules', '.cache'].includes(entry.name), `Unexpected entry ${entry.name}`);
  }
  for (const path of ['src', 'sdk', 'test', 'vendor', 'reference', 'lib', 'native']) paths.push(...await tree(path));
  return records(paths.sort());
}

export async function dependencyRecord() {
  const files = [];
  async function visit(path) {
    for (const entry of (await readdir(join(ROOT, path), { withFileTypes: true })).sort((a, b) => a.name.localeCompare(b.name))) {
      const next = join(path, entry.name);
      if (entry.isDirectory()) await visit(next);
      else if (entry.isSymbolicLink()) files.push({ path: next, link: await readlink(join(ROOT, next)) });
      else { assert(entry.isFile()); files.push(...await records([next])); }
    }
  }
  await visit('node_modules');
  return { entries: files.length, sha256: hash(JSON.stringify(files)) };
}

export function normalizedRuntime(code, immutableReferences) {
  const bytes = getBytes(code);
  for (const ranges of Object.values(immutableReferences)) {
    for (const { start, length } of ranges) bytes.fill(0, start, start + length);
  }
  return hexlify(bytes);
}

export async function build() {
  assert.equal(solc.version(), '0.8.28+commit.7893614a.Emscripten.clang');
  assert.equal(hash(await readFile(join(ROOT, 'node_modules/solc/soljson.js'))), '9ef37cc1d2597ed6d2f706a960f449e33eb9eee920936cea77b11e6f43861970');
  const origins = JSON.parse(await readFile(join(ROOT, 'origins.json')));
  for (const row of [...Object.values(origins.solidityImports), ...origins.licenses, ...origins.accountReferences, ...origins.slhSourceFiles]) {
    assert.equal(hash(await readFile(join(ROOT, row.path))), row.sha256, row.path);
  }
  const sources = {};
  for (const [key, file] of Object.entries(origins.solidityImports)) sources[key] = { content: await readFile(join(ROOT, file.path), 'utf8') };
  for (const name of ['SlhAgentAccount', 'RehearsalToken']) sources[`src/${name}.sol`] = { content: await readFile(join(ROOT, `src/${name}.sol`), 'utf8') };
  const selections = {
    'src/SlhAgentAccount.sol': ['SlhAgentAccount'], 'src/RehearsalToken.sol': ['RehearsalToken'],
    'brainchain/TaskBoard.sol': ['TaskBoard'], 'brainchain/DecisionLog.sol': ['DecisionLog'], 'brainchain/ModelRegistry.sol': ['ModelRegistry'],
  };
  const outputs = ['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.deployedBytecode.immutableReferences'];
  function compile(sources, targets, viaIR, runs) {
    const settings = { optimizer: { enabled: true, runs }, viaIR, evmVersion: 'cancun', metadata: { bytecodeHash: 'none', appendCBOR: false }, outputSelection: Object.fromEntries(Object.entries(targets).map(([path, names]) => [path, Object.fromEntries(names.map(name => [name, outputs]))])) };
    const input = { language: 'Solidity', sources, settings };
    const result = JSON.parse(solc.compile(JSON.stringify(input)));
    assert.equal(result.errors?.filter(error => error.severity === 'error').length ?? 0, 0, JSON.stringify(result.errors));
    return Object.entries(targets).flatMap(([path, names]) => names.map(name => {
      const contract = result.contracts[path][name];
      const bytecode = '0x' + contract.evm.bytecode.object, runtime = '0x' + contract.evm.deployedBytecode.object;
      const immutableReferences = contract.evm.deployedBytecode.immutableReferences;
      assert(getBytes(bytecode).length <= 49152 && getBytes(runtime).length <= 24576, `${name} exceeds code size`);
      return { name, bytecode, runtime, immutableReferences, iface: new Interface(contract.abi),
        build: { name, compilerInputSha256: hash(JSON.stringify(input)), settings, runtimeBytes: getBytes(runtime).length, creationBytes: getBytes(bytecode).length,
          creationCodeHash: keccak256(bytecode), normalizedRuntimeCodeHash: keccak256(normalizedRuntime(runtime, immutableReferences)), immutableReferences,
          warnings: result.errors?.filter(error => error.severity === 'warning').map(error => error.errorCode) ?? [] } };
    }));
  }
  const contracts = compile(sources, selections, true, 200);
  // The uncapped prefix verifier is kept as a reference: its transcript() exposes the roots and step count.
  const prefixSources = {};
  for (const name of ['SlhDsaSha2192sPrefix', 'Sha512Prefix']) prefixSources[`src/${name}.sol`] = { content: await readFile(join(ROOT, `vendor/slh/${name}.sol`), 'utf8') };
  const [reference] = compile(prefixSources, { 'src/SlhDsaSha2192sPrefix.sol': ['SlhDsaSha2192sPrefix'] }, false, 10000);
  assert.equal(keccak256(reference.runtime), PREFIX_RUNTIME_HASH);
  // The capped verifier the account pins: the same hashing plus the WOTS+ step cap.
  const cappedSources = {
    'src/SlhDsaSha2192sCapped.sol': { content: await readFile(join(ROOT, 'src/SlhDsaSha2192sCapped.sol'), 'utf8') },
    'src/Sha512Prefix.sol': { content: await readFile(join(ROOT, 'vendor/slh/Sha512Prefix.sol'), 'utf8') },
  };
  const [verifier] = compile(cappedSources, { 'src/SlhDsaSha2192sCapped.sol': ['SlhDsaSha2192sCapped'] }, false, 10000);
  assert.equal(keccak256(verifier.runtime), VERIFIER_RUNTIME_HASH);
  return [...contracts, verifier, reference];
}
