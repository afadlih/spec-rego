// L026-array-compr: scope, safety reordering and unsafe variables. OPA's safety stage
// (L031, not an ancestor) reorders a body so a variable is bound before use; a
// comprehension needs that part now: captures bound around it, body order is the array's
// order, and a name nothing binds is unsafe in OPA's words. Declared locals are renamed
// apart (shadowing a capture from their declaration on; a reference before it is the
// capture), bodies are stably reordered producer-first (negation after its producers,
// binding nothing itself), and an unbound comprehension name is refused.
import { catalogueEntry } from '../../core/catalogue.js';
import { afterStages } from '../../core/compile.js';
import { CODES, regoError } from '../../core/errors.js';
import { nodeAt } from '../../core/rule-tree.js';
import { comprTerms, isCompr, isNode, isWildcard, patternVars, rename, resetFresh } from './scope.js';
const ROOTS = new Set(['data', 'input']);
let tree = null;
const union = (...sets) => new Set(sets.flatMap((s) => [...s]));
const minus = (set, other) => new Set([...set].filter((n) => !other.has(n)));
function termProduces(term, produced) {
  if (!isNode(term)) return new Set();
  if (term.kind === 'Ref') {
    const headSafe = term.head.kind === 'Var'
      ? ROOTS.has(term.head.name) || produced.has(term.head.name)
      : termInfo(term.head, produced).req.size === 0;
    if (!headSafe) return new Set();
    const out = new Set();
    for (const seg of term.path) {
      if (seg.kind === 'Var') { if (!isWildcard(seg.name)) out.add(seg.name); }
      else if (!isCompr(seg)) patternVars(seg).forEach((v) => out.add(v.name));
    }
    return out;
  }
  return new Set(patternVars(term).map((v) => v.name));
}
function termInfo(term, produced) {
  if (!isNode(term)) return { req: new Set(), prod: new Set() };
  if (term.kind === 'Var') {
    const req = ROOTS.has(term.name) || isWildcard(term.name) || produced.has(term.name)
      ? new Set() : new Set([term.name]);
    return { req, prod: new Set() };
  }
  if (isCompr(term)) return { req: comprRequired(term, produced), prod: new Set() };
  if (term.kind === 'Ref') {
    const head = term.head.kind === 'Var'
      ? termInfo(term.head, produced) : termInfo(term.head, produced);
    const prod = termProduces(term, produced);
    const req = new Set(head.req);
    for (const seg of term.path) {
      if (seg.kind === 'Var') {
        if (prod.size === 0 && !produced.has(seg.name) && !isWildcard(seg.name)
          && head.req.size > 0) req.add(seg.name);
      } else if (isCompr(seg)) termInfo(seg, produced).req.forEach((n) => req.add(n));
      else if (prod.size === 0 && head.req.size > 0) {
        termInfo(seg, produced).req.forEach((n) => req.add(n));
      } else {
        const inner = termInfo(seg, union(produced, prod));
        inner.req.forEach((n) => { if (!prod.has(n)) req.add(n); });
      }
    }
    return { req: minus(req, produced), prod };
  }
  if (term.kind === 'Call') return callInfo(term, produced);
  const parts = term.kind === 'ArrayTerm' || term.kind === 'SetTerm' ? term.items
    : term.kind === 'ObjectTerm' ? term.entries.flat()
      : term.kind === 'Template' ? term.parts : [];
  const req = new Set();
  const prod = new Set();
  parts.forEach((t) => {
    const info = termInfo(t, produced);
    info.req.forEach((n) => req.add(n));
    info.prod.forEach((n) => prod.add(n));
  });
  return { req, prod };
}
function callInfo(term, produced) {
  const name = term.target?.kind === 'builtin' ? term.target.name : null;
  if (name === 'assign') {
    const rhs = termInfo(term.args[1], produced);
    const req = rhs.req;
    const target = term.args[0];
    if (target.kind === 'ObjectTerm') {
      target.entries.forEach(([k]) => termInfo(k, produced).req.forEach((n) => req.add(n)));
    }
    const prod = union(rhs.prod, new Set(patternVars(target).map((v) => v.name)));
    return { req, prod: req.size === 0 ? prod : new Set() };
  }
  if (name === 'eq') {
    const [a, b] = term.args.map((arg) => termInfo(arg, produced));
    const prodA = termProduces(term.args[0], produced);
    const prodB = termProduces(term.args[1], produced);
    if (a.req.size === 0) return { req: new Set(), prod: union(prodB, b.prod) };
    if (b.req.size === 0) return { req: new Set(), prod: union(prodA, a.prod) };
    return { req: union(minus(a.req, prodB), minus(b.req, prodA)), prod: new Set() };
  }
  if (name === 'internal.member_2' || name === 'internal.member_3') {
    const domain = termInfo(term.args[term.args.length - 1], produced);
    const prod = new Set(term.args.slice(0, -1).flatMap((a) => patternVars(a).map((v) => v.name)));
    return { req: domain.req, prod: domain.req.size === 0 ? prod : new Set() };
  }
  const arity = name !== null ? catalogueEntry(name)?.arity
    : term.target?.kind === 'function' ? nodeAt(tree, term.target.path)?.rules?.rules[0]?.args?.length : undefined;
  const req = new Set();
  let prod = new Set();
  term.args.forEach((arg, i) => {
    if (arity !== undefined && term.args.length === arity + 1 && i === arity) {
      prod = new Set(patternVars(arg).map((v) => v.name));
      if (arg.kind === 'ObjectTerm') {
        arg.entries.forEach(([k]) => termInfo(k, produced).req.forEach((n) => req.add(n)));
      }
      if (isCompr(arg)) termInfo(arg, produced).req.forEach((n) => req.add(n));
    } else {
      const info = termInfo(arg, produced);
      info.req.forEach((n) => req.add(n));
      info.prod.forEach((n) => prod.add(n));
    }
  });
  return { req: minus(req, produced), prod: req.size === 0 ? prod : new Set() };
}
function negatedRequired(lit, produced) {
  const req = new Set();
  const walk = (node) => {
    if (Array.isArray(node)) { node.forEach(walk); return; }
    if (!isNode(node)) return;
    if (isCompr(node)) { comprRequired(node, produced).forEach((n) => req.add(n)); return; }
    if (node.kind === 'Var') {
      if (!ROOTS.has(node.name) && !isWildcard(node.name) && !produced.has(node.name)) req.add(node.name);
      return;
    }
    if (node.kind === 'Call') { node.args.forEach(walk); return; }
    for (const [field, value] of Object.entries(node)) {
      if (field !== 'target' && field !== 'fn' && field !== 'text') walk(value);
    }
  };
  walk(lit.term ?? lit.domain);
  if (lit.kind === 'Every') {
    const inner = union(produced, new Set([...patternVars(lit.key), ...patternVars(lit.value)].map((v) => v.name)));
    bodyFixpoint(lit.body, inner).required.forEach((n) => req.add(n));
  }
  return minus(req, produced);
}
function literalInfo(lit, produced) {
  const withReq = new Set();
  (lit.with ?? []).forEach((m) => termInfo(m.value, produced).req.forEach((n) => withReq.add(n)));
  let info;
  if (lit.negated) info = { req: negatedRequired(lit, produced), prod: new Set() };
  else if (lit.kind === 'Some') info = { req: new Set(), prod: new Set() };
  else if (lit.kind === 'SomeIn') {
    const domain = termInfo(lit.domain, produced);
    const prod = union(domain.prod, new Set([...patternVars(lit.key), ...patternVars(lit.value)].map((v) => v.name)));
    info = { req: domain.req, prod: domain.req.size === 0 ? prod : new Set() };
  } else if (lit.kind === 'Every') {
    const domain = termInfo(lit.domain, produced);
    const inner = union(produced, domain.prod, new Set([...patternVars(lit.key), ...patternVars(lit.value)].map((v) => v.name)));
    info = { req: union(domain.req, bodyFixpoint(lit.body, inner).required), prod: new Set() };
  } else if (lit.kind === 'And') {
    const left = bodyFixpoint(lit.left, produced);
    const right = bodyFixpoint(lit.right, left.produced);
    info = { req: union(left.required, right.required), prod: minus(right.produced, produced) };
  } else if (lit.kind === 'Or') {
    const left = bodyFixpoint(lit.left, produced);
    const right = bodyFixpoint(lit.right, produced);
    const prod = new Set([...minus(left.produced, produced)].filter((n) => right.produced.has(n)));
    info = { req: union(left.required, right.required), prod };
  } else info = termInfo(lit.term, produced);
  return { req: union(withReq, info.req), prod: info.prod };
}
function bodyFixpoint(body, initial) {
  const produced = new Set(initial);
  let grew = true;
  while (grew) {
    grew = false;
    for (const lit of body) {
      const info = literalInfo(lit, produced);
      if (info.req.size === 0) {
        for (const name of info.prod) if (!produced.has(name)) { produced.add(name); grew = true; }
      }
    }
  }
  const required = new Set();
  for (const lit of body) literalInfo(lit, produced).req.forEach((n) => required.add(n));
  return { produced, required: minus(required, produced) };
}
function comprRequired(node, outer) {
  const { produced, required } = bodyFixpoint(node.body, outer);
  const req = new Set(required);
  comprTerms(node).forEach((t) => termInfo(t, produced).req.forEach((n) => req.add(n)));
  return minus(req, outer);
}
function checkCompr(node, outerAll) {
  const required = comprRequired(node, outerAll);
  if (required.size > 0) {
    const name = [...required][0];
    throw regoError(CODES.unsafeVar, `var ${name.replace(/^\$compr\d+_/, '')} is unsafe`);
  }
  const innerAll = union(outerAll, bodyFixpoint(node.body, outerAll).produced);
  node.body.forEach((lit) => checkLiteralCompr(lit, innerAll));
  comprTerms(node).forEach((t) => checkTermCompr(t, innerAll));
}
function checkTermCompr(term, outerAll) {
  if (Array.isArray(term)) { term.forEach((t) => checkTermCompr(t, outerAll)); return; }
  if (!isNode(term)) return;
  if (isCompr(term)) { checkCompr(term, outerAll); return; }
  for (const [field, value] of Object.entries(term)) {
    if (field !== 'target' && field !== 'fn') checkTermCompr(value, outerAll);
  }
}
function checkLiteralCompr(lit, outerAll) {
  (lit.with ?? []).forEach((m) => checkTermCompr(m.value, outerAll));
  if (lit.kind === 'Every') {
    checkTermCompr(lit.domain, outerAll);
    const pattern = new Set([...patternVars(lit.key), ...patternVars(lit.value)].map((v) => v.name));
    checkBodyCompr(lit.body, union(outerAll, pattern));
  } else if (lit.kind === 'And' || lit.kind === 'Or') {
    checkBodyCompr(lit.left, outerAll);
    checkBodyCompr(lit.right, outerAll);
  } else checkTermCompr(lit.term ?? lit.domain, outerAll);
}
function checkBodyCompr(body, initial) {
  const all = bodyFixpoint(body, initial).produced;
  body.forEach((lit) => checkLiteralCompr(lit, all));
  return all;
}
function reorderBody(body, initial) {
  const remaining = [...body];
  const ordered = [];
  const produced = new Set(initial);
  while (remaining.length > 0) {
    const at = remaining.findIndex((lit) => literalInfo(lit, produced).req.size === 0);
    if (at === -1) { ordered.push(...remaining); break; }
    const [lit] = remaining.splice(at, 1);
    ordered.push(lit);
    literalInfo(lit, produced).prod.forEach((n) => produced.add(n));
  }
  body.splice(0, body.length, ...ordered);
}
function reorderTermCompr(term) {
  if (Array.isArray(term)) { term.forEach(reorderTermCompr); return; }
  if (!isNode(term)) return;
  if (isCompr(term)) {
    const captures = bodyFixpoint(term.body, []).required;
    reorderBodyDeep(term.body, captures);
    comprTerms(term).forEach(reorderTermCompr);
    return;
  }
  for (const [field, value] of Object.entries(term)) {
    if (field !== 'target' && field !== 'fn') reorderTermCompr(value);
  }
}
function reorderBodyDeep(body, initial) {
  for (const lit of body) {
    (lit.with ?? []).forEach((m) => reorderTermCompr(m.value));
    if (lit.kind === 'Every') {
      reorderTermCompr(lit.domain);
      const pattern = new Set([...patternVars(lit.key), ...patternVars(lit.value)].map((v) => v.name));
      reorderBodyDeep(lit.body, union(initial, pattern, bodyFixpoint(lit.body, union(initial, pattern)).required));
    } else if (lit.kind === 'And' || lit.kind === 'Or') {
      reorderBodyDeep(lit.left, initial);
      reorderBodyDeep(lit.right, initial);
    } else reorderTermCompr(lit.term ?? lit.domain);
  }
  reorderBody(body, initial);
}
afterStages((program) => {
  resetFresh();
  tree = program.tree;
  const rules = [];
  for (const mod of program.modules) {
    for (const rule of mod.rules) {
      for (let link = rule; link !== null && link !== undefined; link = link.else) {
        rename(link.body, new Map());
        rename([link.ref.path, link.key, link.value], new Map());
        rules.push(link);
      }
    }
  }
  rename(program.query, new Map());
  for (const rule of rules) {
    const args = patternVars({ kind: 'ArrayTerm', items: rule.args ?? [] }).map((v) => v.name);
    const all = checkBodyCompr(rule.body, args);
    [rule.ref.path, rule.key, rule.value].forEach((t) => checkTermCompr(t, all));
    reorderBodyDeep(rule.body, args);
    [rule.ref.path, rule.key, rule.value].forEach(reorderTermCompr);
  }
  checkBodyCompr(program.query, []);
  reorderBodyDeep(program.query, []);
});
