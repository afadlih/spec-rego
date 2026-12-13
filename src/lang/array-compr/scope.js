// L026-array-compr scope: declared locals renamed apart, shadowing captures from their
// declaration on; a reference before the declaration is the capture. Negation declares
// nothing around it; an `or` branch's declarations stay in the branch.
const ROOTS = new Set(['data', 'input']);
const isNode = (v) => v !== null && typeof v === 'object' && typeof v.kind === 'string';
const isCompr = (node) => isNode(node) && node.kind.endsWith('Compr');
const comprTerms = (node) => (node.kind === 'ObjectCompr' ? [node.key, node.value] : [node.term]);
const isWildcard = (name) => name === '_' || name.startsWith('_$');
let freshCount = 0;
const resetFresh = () => { freshCount = 0; };
function patternVars(term, out = []) {
  if (!isNode(term)) return out;
  if (term.kind === 'Var') out.push(term);
  else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') term.items.forEach((t) => patternVars(t, out));
  else if (term.kind === 'ObjectTerm') term.entries.forEach(([, v]) => patternVars(v, out));
  return out;
}
const isAssign = (lit) => lit.kind === 'Expr' && lit.term.kind === 'Call'
  && lit.term.target?.kind === 'builtin' && lit.term.target.name === 'assign' && lit.term.args.length === 2;
function rename(node, active) {
  if (Array.isArray(node)) { node.forEach((n) => rename(n, active)); return; }
  if (!isNode(node)) return;
  if (isCompr(node)) { scopeCompr(node, active); return; }
  if (node.kind === 'Var' && active.has(node.name)) { node.name = active.get(node.name); return; }
  for (const [field, value] of Object.entries(node)) {
    if (field === 'target' && node.kind === 'Call') continue;
    if (field === 'fn' && node.kind === 'Call') { rename(value.path, active); continue; }
    if (field === 'with') { value.forEach((m) => rename(m.value, active)); continue; }
    rename(value, active);
  }
}
function declare(vars, active, declared) {
  for (const v of vars) {
    if (!declared.has(v.name)) {
      freshCount += 1;
      active.set(v.name, `$compr${freshCount}_${v.name}`);
      declared.add(v.name);
    }
    v.name = active.get(v.name);
  }
}
function scopeBody(body, active, declared = new Set()) {
  for (const lit of body) {
    if (lit.negated) {
      rename(lit.term ?? lit.domain, active);
      if (lit.kind === 'Every') {
        const inner = new Map(active);
        declare([...patternVars(lit.key), ...patternVars(lit.value)], inner, new Set());
        scopeBody(lit.body, inner);
      }
    } else if (lit.kind === 'Some') declare(lit.vars, active, declared);
    else if (isAssign(lit)) {
      rename(lit.term.args[1], active);
      (lit.with ?? []).forEach((m) => rename(m.value, active));
      const target = lit.term.args[0];
      if (target.kind === 'ObjectTerm') target.entries.forEach(([k]) => rename(k, active));
      declare(patternVars(target), active, declared);
    } else if (lit.kind === 'SomeIn') {
      rename(lit.domain, active);
      declare([...patternVars(lit.key), ...patternVars(lit.value)], active, declared);
    } else if (lit.kind === 'Every') {
      rename(lit.domain, active);
      const inner = new Map(active);
      declare([...patternVars(lit.key), ...patternVars(lit.value)], inner, new Set());
      scopeBody(lit.body, inner);
    } else if (lit.kind === 'And') {
      scopeBody(lit.left, active, declared);
      scopeBody(lit.right, active, declared);
    } else if (lit.kind === 'Or') {
      scopeBody(lit.left, new Map(active), new Set(declared));
      scopeBody(lit.right, new Map(active), new Set(declared));
    } else rename(lit, active);
  }
}
function scopeCompr(node, outer) {
  const active = new Map(outer);
  scopeBody(node.body, active);
  comprTerms(node).forEach((t) => rename(t, active));
}
export { comprTerms, resetFresh, isCompr, isNode, isWildcard, patternVars, rename, scopeBody };
