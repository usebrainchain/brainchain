# Compiler dependency profiles

The package-root manifests and original reports preserve the dependency pins used for the retained experiment. Their Solidity 0.8.28 dependency includes `tmp` 0.0.33, which is covered by published filesystem advisories. Use the separately tested **tmp 0.2.7 profile** for new runs.

From an external copy of this package, apply the profile before installation:

```sh
cp profiles/tmp-0.2.7/package.json package.json
cp profiles/tmp-0.2.7/package-lock.json package-lock.json
npm ci --ignore-scripts
npm audit
```

Then use the probe command in the package README with a fresh report filename. Applying this profile intentionally changes the package-manifest hashes in new reports. It does not change the Solidity source, compiler version, standard compiler input or generated contract bytecode. The retained root manifests and reports remain historical evidence; they have not been silently patched.

The full rerun is [reports/primitives-tmp-0.2.7.json](reports/primitives-tmp-0.2.7.json), SHA-256 `0f21a3536df5d28a05ffc58e78d5e31ae624ed31578cf4d0f774e81af9be82d3`. All original case counts and correctness assertions passed again. The SLH runner generates fresh signatures, so observations for those inputs can change between runs. The selected primitive inputs remain fixed. The profile's [registry audit snapshot](profiles/tmp-0.2.7/audit.json) reported zero known vulnerabilities on 6 December 2026; this is not a security review or a permanent guarantee.

Independent reproduction rebuilt both profiles and matched all four compiler inputs, compiler binary hashes, creation/runtime hashes and source pins apart from the two manifests. All 92 fixed primitive rows and 14 fixed official verifier rows reproduced identical inputs, checked outputs and gas. Both constrained SLH runs still exhausted their gas budgets. The lockfile changes only `tmp` 0.0.33 to 0.2.7 and removes its obsolete `os-tmpdir` dependency.

## Advisory scope

The historical `tmp` dependency is affected by [GHSA-52f5-9888-hmc6](https://github.com/advisories/GHSA-52f5-9888-hmc6) and [GHSA-ph9p-34f9-6g65](https://github.com/advisories/GHSA-ph9p-34f9-6g65). Version 0.2.6 is also affected by [GHSA-7c78-jf6q-g5cm](https://github.com/advisories/GHSA-7c78-jf6q-g5cm); the new profile pins 0.2.7.

Source inspection and an isolated module-load check found that these runners use the `solc` JavaScript API's standard-input compile path without callbacks or SMT. That path did not load `tmp` or `smtsolver.js`. Solidity's separate command-line/SMT path imports the temporary-file module. This bounds the observed exposure of these exact runners; it does not repair the historical installed module or justify using it for arbitrary compiler tooling.
