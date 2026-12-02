# Stage 2 — Algorithm 2 in the emptiness checks

Same machine and OTP as Stage 0. Single runs, so expect some noise on the
small numbers.

## What changed in `descr.ex`

- The emptiness `seen` is replaced by the memo `{trues, falses}`, threaded
  through the emptiness functions and returned with their results.
- `memo_check/3` implements Algorithm 2 at the five places that enter a key:
  the node clause of `empty_seen?/2`, `fun_empty?/2`, `list_empty?/2`,
  `map_empty?/2` and `tuple_empty?/2`.
- `memo_and/2`, `memo_or/2`, `memo_not/1`, `memo_all/3` and `memo_any/3`
  replace `and`, `or`, `not`, `:lists.all/2` and `:lists.any/2` over results
  that carry the memo.
- `phi/5` and `phi_arguments/7` return `{boolean, phi_cache, memo}`; the Φ
  cache stays local to `phi_starter/4`.
- Entry points start from `@empty_memo` and drop the memo: `empty?/1`,
  `subtype?/2` (through `empty_difference_subtype?/2`), `disjoint?/2`
  (through `non_disjoint_intersection?/2`), and wrappers without a memo for
  the normalization and projection callers (`map_empty?/1`, `tuple_empty?/1`,
  `tuple_line_elements_empty?/1`, `fun_line_empty?/2`, `init_map_line_empty?/3`,
  `tuple_line_empty?/3`).
- Option (b), extended: the map literal intersection helpers check field
  emptiness inside `fields_merge/3` callbacks, so they read the memo without
  returning it. `map_line_empty?/4` goes back to the memo of its `try` when it
  catches `:closed`. Both only forget results, which is sound.
- The `opt_*` operations and their own `seen` are untouched.

## Tests and compile

- `module/types` suite: 678 passed.
- `make test_stdlib`: 7843 passed (2235 doctests, 5608 tests), 1 skipped.
- Full compile (`rm -rf lib/*/ebin && make compile`): 65.5 s, then 63.0 s
  (Stage 0: 64.0 s, then 60.6 s). Within noise here; Stage 5 measures it properly.

## Benchmark

`bin/elixir memo-emptiness/stage0/bench.exs 10000`, with larger sizes added
for dense and lists. Full output: `bench_results.txt`.

| family | n | check | Stage 0 | Stage 2 |
|---|---|---|---|---|
| dense | 4 | `subtype?(a, b)` | 6.8 ms | 1.7 ms |
| dense | 4 | `equal?(a, b)` | 12.9 ms | 3.1 ms |
| dense | 5 | `subtype?(a, b)` | 70.6 ms | 5.3 ms |
| dense | 5 | `equal?(a, b)` | 123.2 ms | 8.6 ms |
| dense | 6 | `subtype?(a, b)` | 543.8 ms | 10.4 ms |
| dense | 6 | `equal?(a, b)` | 1213.1 ms | 20.9 ms |
| dense | 7 | `subtype?(a, b)` | 6981.7 ms | 25.1 ms |
| dense | 7 | `equal?(a, b)` | > 10 s | 48.0 ms |
| dense | 8 | `subtype?(a, b)` | > 10 s | 44.3 ms |
| dense | 8 | `equal?(a, b)` | > 10 s | 92.5 ms |
| dense | 12 | `subtype?(a, b)` | not run | 413.0 ms |
| dense | 12 | `equal?(a, b)` | not run | 944.5 ms |
| dense | 16 | `subtype?(a, b)` | not run | 2934.1 ms |
| dense | 16 | `equal?(a, b)` | not run | 4643.4 ms |
| lists | 4 | `subtype?(a, b)` | 3.1 ms | 0.7 ms |
| lists | 4 | `equal?(a, b)` | 6.7 ms | 1.4 ms |
| lists | 5 | `subtype?(a, b)` | 20.6 ms | 1.6 ms |
| lists | 5 | `equal?(a, b)` | 40.8 ms | 2.8 ms |
| lists | 6 | `subtype?(a, b)` | 235.0 ms | 2.9 ms |
| lists | 6 | `equal?(a, b)` | 351.0 ms | 5.3 ms |
| lists | 8 | `subtype?(a, b)` | not run | 9.1 ms |
| lists | 8 | `equal?(a, b)` | not run | 16.7 ms |
| lists | 12 | `subtype?(a, b)` | not run | 59.1 ms |
| lists | 12 | `equal?(a, b)` | not run | 113.8 ms |
| sparse | 16 | `subtype?(a, b)` | 2.5 ms | 2.6 ms |
| sparse | 16 | `equal?(a, b)` | 5.2 ms | 4.7 ms |
| sparse | 32 | `subtype?(a, b)` | 9.8 ms | 13.1 ms |
| sparse | 32 | `equal?(a, b)` | 20.2 ms | 17.4 ms |
| sparse | 64 | `subtype?(a, b)` | 44.8 ms | 44.4 ms |
| sparse | 64 | `equal?(a, b)` | 86.1 ms | 115.5 ms |

The exponential growth is gone: dense now grows polynomially (n = 16
finishes in 3 s), and lists stays under 120 ms at n = 12. Sparse, which was
already polynomial, is unchanged within noise (64 `equal?` is a bit slower);
the cost of the memo itself is for Stage 5, along with dense at large n.
