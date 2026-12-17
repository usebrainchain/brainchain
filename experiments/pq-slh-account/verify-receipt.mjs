import assert from 'node:assert/strict';
import { verifyReceipt } from './sdk/receipts.mjs';

const chunks = [];
let size = 0;
for await (const chunk of process.stdin) {
  size += chunk.length;
  assert(size <= 131072, 'Receipt input exceeds limit');
  chunks.push(chunk);
}
const { envelope, expected } = JSON.parse(Buffer.concat(chunks).toString());
assert.equal(verifyReceipt(envelope, expected), true);
console.log(JSON.stringify({ valid: true }));
