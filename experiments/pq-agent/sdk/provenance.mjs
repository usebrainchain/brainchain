import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { lstat, readFile, readdir } from "node:fs/promises";
import { join, relative, sep } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = fileURLToPath(new URL("../", import.meta.url));
const directories = ["src", "sdk", "scripts"];
const configuration = ["foundry.toml", "package.json", "package-lock.json"];
const code = /\.(?:sol|mjs|cjs|js|mts|cts|ts)$/;
const excluded = new Set(["node_modules", "lib", "test", "tests", "reports", "artifacts", "out", "cache"]);

function relevant(path) {
  if (configuration.includes(path)) return true;
  const parts = path.split("/");
  return directories.includes(parts[0]) && code.test(parts.at(-1))
    && !parts.some((part) => part.startsWith(".") || excluded.has(part));
}

function git(root, args) {
  return execFileSync("git", args, { cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });
}

async function sourceFiles(root, path) {
  const absolute = join(root, path);
  const stat = await lstat(absolute);
  if (stat.isSymbolicLink()) throw new Error(`Source paths must not be symlinks: ${path}`);
  if (stat.isFile()) return relevant(path) ? [path] : [];
  if (!stat.isDirectory()) throw new Error(`Unsupported source path: ${path}`);
  const files = [];
  for (const entry of await readdir(absolute, { withFileTypes: true })) {
    if (entry.name.startsWith(".") || excluded.has(entry.name)) continue;
    const child = relative(root, join(absolute, entry.name)).split(sep).join("/");
    if (entry.isDirectory() || entry.isSymbolicLink() || relevant(child)) {
      files.push(...await sourceFiles(root, child));
    }
  }
  return files;
}

export async function sourceRecord(root = ROOT) {
  const revision = git(root, ["rev-parse", "--verify", "HEAD"]).trim();
  const paths = (await Promise.all([...directories, ...configuration].map((path) => sourceFiles(root, path)))).flat().sort();
  const files = await Promise.all(paths.map(async (path) => {
    const contents = await readFile(join(root, path));
    return { path, sha256: createHash("sha256").update(contents).digest("hex"), bytes: contents.length };
  }));
  const tracked = new Set(git(root, ["ls-files", "-z", "--", ...directories, ...configuration]).split("\0"));
  const changed = git(root, ["diff", "--name-only", "--relative", "-z", "HEAD", "--", ...directories, ...configuration]).split("\0");
  const dirty = changed.some(relevant) || paths.some((path) => !tracked.has(path));
  const sha256 = createHash("sha256").update(JSON.stringify(files)).digest("hex");
  return { version: "brainchain.pq-source.v1", revision, dirty, sha256, files };
}

export async function assertSourceUnchanged(planned, root = ROOT) {
  const current = await sourceRecord(root);
  assert.deepEqual(current, planned, "Prototype source changed after the deployment plan was prepared; prepare a new plan before sending");
  return current;
}
