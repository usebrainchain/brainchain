import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const sha = bytes => createHash("sha256").update(bytes).digest("hex");
const input = name => readFileSync(new URL(name, import.meta.url), "utf8");
const gethBytes = input("../reports/geth-boundary.json");
const anvilBytes = input("../reports/anvil-boundary.json");
const geth = JSON.parse(gethBytes);
const anvil = JSON.parse(anvilBytes);
const baseline = input("../reports/gas-replay.json");
assert.equal(sha(baseline), geth.reportSha256);
assert.equal(sha(baseline), anvil.reportSha256);
assert.equal(sha(gethBytes), anvil.boundariesSha256);
assert.equal(sha(input("anvil-boundary.mjs")), anvil.scriptSha256);
assert.equal(sha(input("geth-replay/TraceBudget.lean")), geth.sourceSha256["TraceBudget.lean"]);
assert.equal(geth.cases.length, 69);
assert.equal(anvil.cases.length, 69);
const controls = JSON.parse(baseline).cases;
const txs = new Set();
for (const [i, g] of geth.cases.entries()) {
  const a = anvil.cases[i];
  for (const k of ["method", "digest", "uriBytes", "limit", "binding", "failGasUsed", "duplicateGasUsed", "duplicateError"]) {
    assert.equal(g[k], a[k], k);
  }
  for (const stage of ["fail", "retry", "duplicate", "pass"]) {
    const hash = g[stage + "Hash"];
    assert.equal(hash, a[stage + "Hash"]);
    assert.match(hash, /^0x[a-f0-9]{64}$/);
    txs.add(hash);
  }
  assert.equal(controls[i].digest, g.digest);
  assert.equal(controls[i].outcome.gasUsed, g.gasUsed);
  assert.equal(g.gasUsed, a.passGasUsed);
  assert(g.limit < 12_000_000 && g.limit >= g.beforeRefund && g.beforeRefund >= g.gasUsed);
  if (g.method === "postTask") {
    assert.equal(g.fault.escrowBeforeRollback, 5_000_000);
    assert.equal(g.fault.op, "SSTORE");
    assert.equal(g.fault.gas, 2300);
  }
}
assert.equal(txs.size, 276);
assert.equal(geth.summary.peakLimit, Math.max(...geth.cases.map(c => c.limit)));
assert.equal(geth.summary.peakLimit, 11_546_767);
assert.deepEqual(geth.cases.filter(c => c.method === "postTask").map(c => c.uriBytes).sort((a,b) => a-b), Array.from({length:65},(_,i) => i));

const template = input("retry.html.in");
const embed = s => Buffer.from(s).toString("base64");
process.stdout.write(template.replace("__GETH_DATA__", embed(gethBytes)).replace("__ANVIL_DATA__", embed(anvilBytes))
  .replace("__GETH_SHA__", sha(gethBytes)).replace("__ANVIL_SHA__", sha(anvilBytes)));
