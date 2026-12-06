import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../', import.meta.url));
const pins = new Map([
  ['lib/ethdilithium', 'ccdc874beed00253e5ed7818c0c4d40fb3989ccc'],
  ['lib/ethdilithium/lib/InterfaceVerifier', '5ec0596c7fad2fcdde8bdb2dd50565858c84007c'],
  ['lib/ethdilithium/lib/sstore2', '0a28fe61b6e81de9a05b462a24b9f4ba8c70d5b7'],
  ['lib/forge-std', 'f3dae6e6ee381f25eb6a246f7da9b85c91a68219'],
  ['lib/openzeppelin-contracts', 'dbb6104ce834628e473d2173bbc9d47f81a9eec3'],
  ['lib/brainchain', '9a056ff7e27f1a416cb7634b5e0da244d6c1e87a'],
]);

for (const [path, expected] of pins) {
  const actual = execFileSync('git', ['-C', path, 'rev-parse', 'HEAD'], { cwd: root, encoding: 'utf8' }).trim();
  assert.equal(actual, expected, `Unexpected revision: ${path}`);
  execFileSync('git', ['-C', path, 'diff', '--quiet', 'HEAD', '--'], { cwd: root, stdio: 'pipe' });
  const untracked = execFileSync('git', ['-C', path, 'ls-files', '--others', '--exclude-standard'], { cwd: root, encoding: 'utf8' }).trim();
  assert.equal(untracked, '', `Untracked dependency files: ${path}`);
}

const helper = readFileSync(new URL('../lib/ethdilithium/test/f1600_170.hex', import.meta.url));
assert.equal(
  createHash('sha256').update(helper).digest('hex'),
  'f26320c4be54bdf71270d0ca92a6cf665966f0a320b84676aa75d5fa3dc612c4',
  'Unexpected Keccak helper artifact',
);

execFileSync(process.execPath, ['js/test_mldsa65.js'], {
  cwd: new URL('../lib/ethdilithium/', import.meta.url),
  stdio: 'inherit',
});
console.log('Pinned dependencies, helper artifact, and ML-DSA-65 upstream vectors verified.');
