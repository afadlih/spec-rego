// L026-array-compr: array comprehensions `[t | body]`. Expected outcomes are OPA v1.23.0's.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const input = '{"a":[1,2,2],"o":{"b":2,"a":1}}';
const run = (query, extra = {}) => rego({ query, input, ...extra });
const bindings = (query, extra) => JSON.parse(run(query, extra)).map((row) => row.bindings ?? {});

test('every value of the term, in body order, duplicates kept', () => {
  assert.deepEqual(bindings('x := [v | v := input.a[_]]'), [{ x: [1, 2, 2] }]);
  assert.deepEqual(bindings('x := [v | v := input.a[_]; v > 1]'), [{ x: [2, 2] }]);
  assert.deepEqual(bindings('x := [v | v := input.o[k]]'), [{ x: [1, 2] }]);
  assert.deepEqual(bindings('x := [1 | input.a[_] > 1]'), [{ x: [1, 1] }]);
});

test('a body that never holds is the empty array, not undefined', () => {
  assert.deepEqual(bindings('x := [1 | false]'), [{ x: [] }]);
  assert.deepEqual(bindings('x := [v | v := input.zzz]'), [{ x: [] }]);
  assert.deepEqual(bindings('x := [input.zzz | true]'), [{ x: [] }]);
});

test('captures are seen, declared locals shadow them, nothing leaks', () => {
  assert.deepEqual(bindings('a := 2; x := [v | v := a]'), [{ a: 2, x: [2] }]);
  assert.deepEqual(bindings('x := 1; y := [x | x := 2]; x == 1'), [{ x: 1, y: [2] }]);
  assert.deepEqual(bindings('a := 1; x := [v | v := a; a := 2]'), [{ a: 1, x: [1] }]);
  assert.deepEqual(bindings('v := 9; x := [v | some v; v = 1]'), [{ v: 9, x: [1] }]);
});

test('nested comprehensions and unification', () => {
  assert.deepEqual(bindings('x := [[v | v := input.a[_]] | true]'), [{ x: [[1, 2, 2]] }]);
  assert.deepEqual(bindings('[v | v := input.a[_]] = [1, 2, 2]'), [{}]);
  assert.deepEqual(bindings('x := [v |\n v := 1\n v > 0\n]'), [{ x: [1] }]);
});

test('in a rule head and a rule body', () => {
  const modules = ['package t\n\np := [v | v := input.a[_]; v > 1]\n\nq if { [v | v := input.a[_]] == [1, 2, 2] }'];
  assert.deepEqual(bindings('data.t.p = x; data.t.q', { modules }), [{ x: [2, 2] }]);
});

test('a variable nothing binds is unsafe', () => {
  for (const query of ['x := [v | v > 1]', 'x := [v | y := 1]', 'x := [v | v = y]']) {
    assert.throws(() => run(query), (err) => err.code === 'rego_unsafe_var_error' && err.message === 'var v is unsafe', query);
  }
});

test('an empty body is a parse error', () => {
  assert.throws(() => run('x := [v | ]'), (err) => err.code === 'rego_parse_error');
  assert.throws(() => run('x := [v | v := 1;]'), (err) => err.code === 'rego_parse_error');
});

test('safety reordering binds before use, in and around the comprehension', () => {
  assert.deepEqual(bindings('x := [v | v > 1; v = input.a[_]]'), [{ x: [2, 2] }]);
  assert.deepEqual(bindings('x := [v | some v; v > 1; v = input.a[_]]'), [{ x: [2, 2] }]);
  assert.deepEqual(bindings('x := [v | v = y; y = input.a[_]]'), [{ x: [1, 2, 2] }]);
  assert.deepEqual(bindings('y := [v | v := x]; x = 2'), [{ x: 2, y: [2] }]);
  assert.deepEqual(bindings('x := [v | [w | w := v] == [1]; v = input.a[_]]'), [{ x: [1] }]);
  assert.deepEqual(bindings('x := [k | v := input.o[k]]'), [{ x: ['a', 'b'] }]);
});

test('a capture before its declaration, and a negation variable, are unsafe unbound', () => {
  assert.deepEqual(bindings('v := 9; x := [v | v > 1; v := input.a[_]]'), [{ v: 9, x: [1, 2, 2] }]);
  for (const query of ['x := [v | v > 1; v := input.a[_]]', 'x := [v | some v; not input.o[v]]']) {
    assert.throws(() => run(query), (err) => err.code === 'rego_unsafe_var_error' && err.message === 'var v is unsafe', query);
  }
});
