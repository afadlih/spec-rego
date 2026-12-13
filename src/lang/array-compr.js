// L026-array-compr: Array comprehensions `[t | body]` (DESIGN.md "Leaves" and "Evaluation").
//
// The comprehension is one value: the array of every value its term takes under an env its body
// yields, in the order the body yields them, duplicates kept. The body sees the variables bound
// around the comprehension (its captures); a local the body declares (`:=`, `some`, `some … in`)
// shadows a capture of its name from its declaration on, and no binding the body makes leaks
// into the env the comprehension itself is evaluated under, so the pair it yields carries that
// outer env unchanged. A body that never holds gives the empty array, never undefined. A
// variable of the body or the term that nothing binds, inside or around the comprehension, is
// OPA's unsafe-variable error.
import { evalBody, evaluate } from '../core/eval.js';
import { defineNode, defineSyntax } from '../core/registry.js';
import { arrayOf } from '../core/value.js';
import './array-compr/safety.js';
function parseArrayCompr(p, term, open) {
  const body = p.parseBody(']');
  if (body.length === 0) p.fail('expected expression after "|"');
  return { kind: 'ArrayCompr', text: p.text(open), term, body };
}
function* evalArrayCompr(node, env) {
  const values = [];
  for (const inner of evalBody(node.body, env)) {
    for (const [value] of evaluate(node.term, inner)) values.push(value);
  }
  yield [arrayOf(values), env];
}
defineSyntax('comprehension', 'array', parseArrayCompr);
defineNode('ArrayCompr', evalArrayCompr);
