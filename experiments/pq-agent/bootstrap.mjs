import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { mkdir } from "node:fs/promises";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
const root = fileURLToPath(new URL("./", import.meta.url));
const manifest = JSON.parse(readFileSync(join(root, "BUNDLE.json"), "utf8"));
const pins = [
  [
    "lib/ethdilithium",
    "https://github.com/ZKNoxHQ/ETHDILITHIUM.git",
    "ccdc874beed00253e5ed7818c0c4d40fb3989ccc"
  ],
  [
    "lib/ethdilithium/lib/InterfaceVerifier",
    "https://github.com/ZKNOXHQ/InterfaceVerifier.git",
    "5ec0596c7fad2fcdde8bdb2dd50565858c84007c"
  ],
  [
    "lib/ethdilithium/lib/sstore2",
    "https://github.com/0xsequence/sstore2.git",
    "0a28fe61b6e81de9a05b462a24b9f4ba8c70d5b7"
  ],
  [
    "lib/forge-std",
    "https://github.com/foundry-rs/forge-std.git",
    "f3dae6e6ee381f25eb6a246f7da9b85c91a68219"
  ],
  [
    "lib/openzeppelin-contracts",
    "https://github.com/OpenZeppelin/openzeppelin-contracts.git",
    "dbb6104ce834628e473d2173bbc9d47f81a9eec3"
  ],
  [
    "lib/brainchain",
    "https://github.com/usebrainchain/brainchain.git",
    "9a056ff7e27f1a416cb7634b5e0da244d6c1e87a"
  ]
];
const gitEnv = Object.fromEntries(Object.entries(process.env).filter(([key]) => !key.startsWith("GIT_")));
Object.assign(gitEnv, { GIT_AUTHOR_NAME: "Mizuki", GIT_AUTHOR_EMAIL: "kamiyo-ai@users.noreply.github.com", GIT_COMMITTER_NAME: "Mizuki", GIT_COMMITTER_EMAIL: "kamiyo-ai@users.noreply.github.com" });
function git(cwd, args) { return execFileSync("git", args, { cwd, env: gitEnv, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] }).trim(); }
try {
  for (const file of manifest.files) {
    assert(!file.path.startsWith("/") && !file.path.split("/").includes(".."));
    assert.equal(createHash("sha256").update(readFileSync(join(root, file.path))).digest("hex"), file.sha256, "Bundle file differs: " + file.path);
  }
  if (!existsSync(join(root, ".git"))) {
    git(root, ["init", "--initial-branch=main"]);
    git(root, ["add", "--", "."]);
    git(root, ["-c", "user.name=Mizuki", "-c", "user.email=kamiyo-ai@users.noreply.github.com", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "commit", "-m", "record pq account source snapshot"]);
  }
  for (const [path, url, revision] of pins) {
    const target = join(root, path);
    await mkdir(dirname(target), { recursive: true });
    if (!existsSync(join(target, ".git"))) {
      await mkdir(target, { recursive: true });
      git(target, ["init"]);
      git(target, ["fetch", "--depth=1", url, revision]);
      git(target, ["checkout", "--detach", "FETCH_HEAD"]);
    }
    assert.equal(git(target, ["rev-parse", "HEAD"]), revision, "Dependency revision differs: " + path);
    git(target, ["diff", "--quiet", "HEAD", "--"]);
  }
  console.log("Public dependencies checked. Run npm ci, node scripts/check-upstream.mjs, npm test and npm run rehearse.");
} catch {
  console.error("Bootstrap failed. Check bundle hashes, Git availability, public repository access and dependency revisions.");
  process.exitCode = 1;
}
