import { constants, readSync } from "node:fs";
import { open, writeFile } from "node:fs/promises";
import { parseArgs } from "node:util";

export function argumentsFor(commands, options = {}) {
  const { values, positionals } = parseArgs({ options: { "password-fd": { type: "string" }, ...options }, allowPositionals: true });
  const [command, ...paths] = positionals;
  if (!Object.hasOwn(commands, command) || paths.length !== commands[command]) throw new Error("Invalid command or number of file arguments");
  return { command, paths, passwordFd: values["password-fd"], values };
}

export function readPassword(value) {
  if (typeof value !== "string" || !/^[1-9][0-9]*$/.test(value) || Number(value) < 3 || !Number.isSafeInteger(Number(value))) {
    throw new Error("Supply --password-fd with an open descriptor of 3 or higher; never put the password in arguments or environment variables");
  }
  const buffer = Buffer.alloc(1025);
  let length = 0;
  try {
    while (length < buffer.length) {
      const count = readSync(Number(value), buffer, length, buffer.length - length, null);
      if (count === 0) break;
      length += count;
    }
    if (length === 0 || length > 1024) throw new Error("Password must contain 1–1024 bytes");
    return Buffer.from(buffer.subarray(0, length));
  } finally {
    buffer.fill(0);
  }
}

export async function readJson(path) {
  const file = await open(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const stat = await file.stat();
    if (!stat.isFile() || stat.size > 512 * 1024) throw new Error("Expected a JSON file no larger than 512 KiB");
    const buffer = Buffer.alloc(512 * 1024 + 1);
    let length = 0;
    while (length < buffer.length) {
      const { bytesRead } = await file.read(buffer, length, buffer.length - length, null);
      if (bytesRead === 0) break;
      length += bytesRead;
    }
    if (length > 512 * 1024) throw new Error("JSON file exceeds 512 KiB");
    try { return JSON.parse(buffer.subarray(0, length).toString("utf8")); }
    catch { throw new Error("Invalid JSON input"); }
  } finally {
    await file.close();
  }
}

export async function writeJson(path, value) {
  await writeFile(path, JSON.stringify(value, null, 2) + "\n", { mode: 0o600, flag: "wx" });
}
