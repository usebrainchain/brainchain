import { readFile } from "node:fs/promises";
import { verifyReceipt } from "../sdk/receipts.mjs";

const [receiptPath, contextPath, ...extra] = process.argv.slice(2);
if (!receiptPath || !contextPath || extra.length) {
  console.error("Usage: node scripts/verify-receipt.mjs receipt.json trusted-context.json");
  process.exitCode = 1;
} else {
  try {
    const [receipt, context] = await Promise.all([receiptPath, contextPath].map(async (path) => JSON.parse(await readFile(path, "utf8"))));
    const valid = verifyReceipt(receipt, context);
    console.log(valid ? "Valid signature and expected task context. Work acceptance and payment are not checked." : "Invalid signature or task context.");
    if (!valid) process.exitCode = 1;
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
