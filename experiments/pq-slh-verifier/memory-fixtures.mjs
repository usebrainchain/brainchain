import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
const decode = value => Buffer.from(value.slice(2), 'hex');
const hash = value => createHash('sha256').update(value).digest('hex');

export function retainedCases(report, vectors) {
  const fixture = report.publicFixture;
  const base = { key: decode(fixture.publicKey), signature: decode(fixture.signature), message: decode(fixture.payload), context: decode(fixture.context) };
  const cases = report.results.map(row => {
    let input = { ...base };
    if (row.tcId) {
      const test = vectors.cases.find(test => test.tcId === row.tcId); assert(test);
      input = Object.fromEntries([['key', 'pk'], ['signature', 'signature'], ['message', 'message'], ['context', 'context']].map(([to, from]) => [to, Buffer.from(test[from], 'hex')]));
    } else {
      switch (row.name) {
        case 'fresh fixed-context 32-byte payload': break;
        case 'valid255-byte context': input.context = decode(fixture.maxContext); input.signature = decode(fixture.maxContextSignature); break;
        case 'changed message': case 'changed context': case 'changed public seed': case 'changed signature R': {
          const field = { 'changed message': 'message', 'changed context': 'context', 'changed public seed': 'key', 'changed signature R': 'signature' }[row.name];
          input[field] = Buffer.from(input[field]); input[field][0] ^= 1; break;
        }
        case 'changed FORS secret': case 'changed WOTS value': case 'changed XMSS authentication node': {
          input.signature = Buffer.from(input.signature);
          input.signature[{ 'changed FORS secret': 24, 'changed WOTS value': 6144, 'changed XMSS authentication node': 7368 }[row.name]] ^= 1; break;
        }
        case 'changed public root': input.key = Buffer.from(input.key); input.key[24] ^= 1; break;
        case 'double Pure framing': input.message = Buffer.concat([Buffer.from([0, input.context.length]), input.context, input.message]); break;
        case 'short key': input.key = input.key.subarray(0, 47); break;
        case 'extended key': input.key = Buffer.concat([input.key, Buffer.from([0])]); break;
        case 'short signature': input.signature = input.signature.subarray(0, 16223); break;
        case 'extended signature': input.signature = Buffer.concat([input.signature, Buffer.from([0])]); break;
        case 'oversized context': input.context = Buffer.alloc(256); break;
        case 'oversized message': input.message = Buffer.alloc(8193); break;
        default: {
          const match = /^128 KiB (key|signature|message|context) rejected before memory copy$/.exec(row.name); assert(match, 'Unknown retained fixture');
          input[match[1]] = Buffer.alloc(128 * 1024, 0xa5);
        }
      }
    }
    for (const [field, bytes] of Object.entries(input)) assert.equal(hash(bytes), row.inputSha256[field], `${row.name}: retained ${field} differs`);
    return { ...input, row };
  });
  assert.equal(cases.length, 35);
  return { cases, adapters: report.adapterResults.map(row => ({ ...base, signature: decode(row.expected ? fixture.signature : fixture.maxContextSignature), row })) };
}
