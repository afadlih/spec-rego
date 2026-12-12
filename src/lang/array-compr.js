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

import { catalogueEntry } from '../core/catalogue.js';
import { afterStages } from '../core/compile.js';
import { CODES, regoError } from '../core/errors.js';
import { evalBody, evaluate } from '../core/eval.js';
import { defineNode, defineSyntax } from '../core/registry.js';
import { nodeAt } from '../core/rule-tree.js';
import { arrayOf } from '../core/value.js';

// `[term | body]`: the first element (`term`) is read and the `|` consumed by the collections
// leaf's parser; the body runs to the closing `]`, which parseBody consumes. An empty body is
// no comprehension: `[x | ]` is a parse error, as OPA's is.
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

// ---- scope: declared locals renamed apart, unsafe variables refused ----

const ROOTS = new Set(['data', 'input']);
const isNode = (v) => v !== null && typeof v === 'object' && typeof v.kind === 'string';
let freshCount = 0;
let tree = null;

// The variables a pattern declares: a variable, or an array/object pattern's variables (an
// object's values, never its keys).
function patternVars(term, out = []) {
  if (!isNode(term)) return out;
  if (term.kind === 'Var') out.push(term);
  else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') term.items.forEach((t) => patternVars(t, out));
  else if (term.kind === 'ObjectTerm') term.entries.forEach(([, v]) => patternVars(v, out));
  return out;
}

const isAssign = (lit) => lit.kind === 'Expr' && lit.term.kind === 'Call'
  && lit.term.target?.kind === 'builtin' && lit.term.target.name === 'assign' && lit.term.args.length === 2;

// `node` with every variable `active` renames renamed, a nested comprehension scoped by
// scopeCompr. A call's name and a `with` target are paths, never locals, so they stand.
function rename(node, active) {
  if (Array.isArray(node)) { node.forEach((n) => rename(n, active)); return; }
  if (!isNode(node)) return;
  if (node.kind === 'ArrayCompr') { scopeCompr(node, active); return; }
  if (node.kind === 'Var' && active.has(node.name)) { node.name = active.get(node.name); return; }
  for (const [field, value] of Object.entries(node)) {
    if (field === 'target' && node.kind === 'Call') continue;
    if (field === 'fn' && node.kind === 'Call') { rename(value.path, active); continue; }
    if (field === 'with') { value.forEach((m) => rename(m.value, active)); continue; }
    rename(value, active);
  }
}

// Declares `vars` in `active` under fresh names, the declaration sites themselves renamed.
function declare(vars, active) {
  for (const v of vars) {
    if (!active.has(v.name) || !v.name.startsWith('$compr')) {
      freshCount += 1;
      active.set(v.name, `$compr${freshCount}_${v.name}`);
    }
    v.name = active.get(v.name);
  }
}

// One body, in order, under the renames `active` (mutated as declarations land): a reference
// before a declaration keeps the outer name it had, as OPA's rewriteLocalVars leaves it.
function scopeBody(body, active) {
  for (const lit of body) {
    if (lit.kind === 'Some') declare(lit.vars, active);
    else if (isAssign(lit)) {
      rename(lit.term.args[1], active);
      (lit.with ?? []).forEach((m) => rename(m.value, active));
      const target = lit.term.args[0];
      if (target.kind === 'ObjectTerm') target.entries.forEach(([k]) => rename(k, active));
      declare(patternVars(target), active);
    } else if (lit.kind === 'SomeIn') {
      rename(lit.domain, active);
      declare([...patternVars(lit.key), ...patternVars(lit.value)], active);
    } else if (lit.kind === 'Every') {
      rename(lit.domain, active);
      const inner = new Map(active);
      declare([...patternVars(lit.key), ...patternVars(lit.value)], inner);
      scopeBody(lit.body, inner);
    } else if (lit.kind === 'And' || lit.kind === 'Or') {
      scopeBody(lit.left, active);
      scopeBody(lit.right, active);
    } else rename(lit, active);
  }
}

// A comprehension's scope: its body's declarations are its own, its term sees them, and the
// renames already active around it (an outer comprehension's locals) are its captures.
function scopeCompr(node, outer) {
  const active = new Map(outer);
  scopeBody(node.body, active);
  rename(node.term, active);
}

// The names `term` needs bound before it, and those it binds, under `produced`: the safety
// reading of the modules stage, with a comprehension's own body checked as it is met.
function termSafety(term, produced, required) {
  if (!isNode(term)) return;
  if (term.kind === 'Var') {
    if (!ROOTS.has(term.name) && !produced.has(term.name)) required.push(term.name);
  } else if (term.kind === 'Ref') {
    let headSafe = true;
    if (term.head.kind === 'Var') {
      headSafe = ROOTS.has(term.head.name) || produced.has(term.head.name);
      if (!headSafe) required.push(term.head.name);
    } else termSafety(term.head, produced, required);
    for (const seg of term.path) {
      if (!headSafe) termSafety(seg, produced, required);
      else if (seg.kind === 'Var') produced.add(seg.name);
      else {
        const req = [];
        termSafety(seg, produced, req);
        req.forEach((n) => { if (!produced.has(n)) produced.add(n); });
      }
    }
  } else if (term.kind === 'Call') callSafety(term, produced, required);
  else if (term.kind === 'ArrayCompr') comprSafety(term, produced);
  else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') term.items.forEach((t) => termSafety(t, produced, required));
  else if (term.kind === 'ObjectTerm') term.entries.flat().forEach((t) => termSafety(t, produced, required));
  else if (term.kind === 'Template') term.parts.forEach((t) => termSafety(t, produced, required));
}

function callSafety(term, produced, required) {
  const name = term.target?.kind === 'builtin' ? term.target.name : null;
  if (name === 'assign') {
    termSafety(term.args[1], produced, required);
    patternVars(term.args[0]).forEach((v) => produced.add(v.name));
    return;
  }
  if (name === 'eq') {
    const sides = term.args.map((arg) => {
      const own = new Set(produced);
      const req = [];
      termSafety(arg, own, req);
      return { own, req, pat: patternVars(arg).map((v) => v.name) };
    });
    sides.forEach(({ own }) => own.forEach((n) => produced.add(n)));
    sides.forEach(({ req, pat }, i) => {
      const other = sides[1 - i];
      if (other.req.every((n) => produced.has(n) || pat.includes(n))) pat.forEach((n) => produced.add(n));
      req.forEach((n) => required.push(n));
    });
    return;
  }
  term.args.forEach((arg) => termSafety(arg, produced, required));
  const arity = name !== null ? catalogueEntry(name)?.arity
    : term.target?.kind === 'function' ? nodeAt(tree, term.target.path)?.rules?.rules[0]?.args?.length : undefined;
  if (arity !== undefined && term.args.length === arity + 1) {
    patternVars(term.args[arity]).forEach((v) => produced.add(v.name));
  }
}

// A body under `initial`: what it produces, and what it needs from around it. A negated
// literal binds nothing: everything of it must already be produced.
function bodySafety(body, initial) {
  const produced = new Set(initial);
  const required = [];
  for (const lit of body) {
    (lit.with ?? []).forEach((m) => termSafety(m.value, produced, required));
    if (lit.negated) {
      const inner = new Set(produced);
      const req = [];
      if (lit.kind === 'Expr') termSafety(lit.term, inner, req);
      req.forEach((n) => required.push(n));
      inner.forEach((n) => { if (!produced.has(n)) required.push(n); });
    } else if (lit.kind === 'Expr') termSafety(lit.term, produced, required);
    else if (lit.kind === 'SomeIn') {
      termSafety(lit.domain, produced, required);
      [...patternVars(lit.key), ...patternVars(lit.value)].forEach((v) => produced.add(v.name));
    } else if (lit.kind === 'Every') {
      termSafety(lit.domain, produced, required);
      const inner = new Set(produced);
      [...patternVars(lit.key), ...patternVars(lit.value)].forEach((v) => inner.add(v.name));
      bodySafety(lit.body, inner).required.forEach((n) => required.push(n));
    } else if (lit.kind === 'And' || lit.kind === 'Or') {
      for (const side of [lit.left, lit.right]) {
        const sub = bodySafety(side, produced);
        sub.required.forEach((n) => required.push(n));
        sub.produced.forEach((n) => produced.add(n));
      }
    }
  }
  return { produced, required };
}

// A comprehension under the names produced around it: its body and term may use those and
// what the body itself produces; anything else is unsafe, in the order it is met.
function comprSafety(node, outer) {
  const { produced, required } = bodySafety(node.body, outer);
  const termRequired = [];
  termSafety(node.term, new Set(produced), termRequired);
  for (const name of [...required, ...termRequired]) {
    if (!produced.has(name) && !outer.has(name) && !name.startsWith('_$')) {
      throw regoError(CODES.unsafeVar, `var ${name.replace(/^\$compr\d+_/, '')} is unsafe`);
    }
  }
}

// Every comprehension of the program, scoped and checked: rules (their heads see their
// bodies' names) and the query, each body in source order.
function checkBody(body, initial) {
  const { produced } = bodySafety(body, initial);
  return produced;
}

afterStages((program) => {
  freshCount = 0;
  tree = program.tree;
  const bodies = [];
  for (const mod of program.modules) {
    for (const rule of mod.rules) {
      for (let link = rule; link !== null && link !== undefined; link = link.else) {
        rename(link.body, new Map());
        rename([link.ref.path, link.key, link.value], new Map());
        bodies.push(link);
      }
    }
  }
  rename(program.query, new Map());
  for (const rule of bodies) {
    const initial = patternVars({ kind: 'ArrayTerm', items: rule.args ?? [] }).map((v) => v.name);
    const produced = checkBody(rule.body, initial);
    const required = [];
    [...rule.ref.path, rule.key, rule.value].forEach((t) => termSafety(t, new Set(produced), required));
  }
  checkBody(program.query, []);
});
