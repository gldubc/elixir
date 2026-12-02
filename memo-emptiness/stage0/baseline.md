# Stage 0 — baseline on #16246

Measured at `65879dd` (head of #16246), OTP 27.3.4, a 2-core Linux machine.

## Tests

`module/types` suite: 678 passed (7 doctests, 671 tests).

    cd lib/elixir
    ../../bin/elixir -r test/elixir/test_helper.exs -pr 'test/elixir/module/types/*_test.exs'

## Full compile

`rm -rf lib/*/ebin && make compile`: 64.0 s, then 60.6 s.

The memo also changes the emptiness checks of non-recursive lists, maps and
tuples, so this number is the one to watch for regressions.

## Benchmark

`bench.exs` compares a recursive system `a` with a copy `b` built with an
extra, unused equation: `b` is a distinct node with the same meaning (in
#16246, the same equations give the same node, which is short-circuited).

- dense: `x_i = nil or {t_ij, x_j}` for every `j` in `1..n`
- sparse: `x_i = nil or {a_i, x_(i+1)} or {b_i, x_1}`
- lists: `x_i = nil or [{t_ij, x_j} for every j]`

| family | n | `subtype?(a, b)` | `equal?(a, b)` |
|---|---|---|---|
| dense | 4 | 6.8 ms | 12.9 ms |
| dense | 5 | 70.6 ms | 123.2 ms |
| dense | 6 | 543.8 ms | 1213.1 ms |
| dense | 7 | 6981.7 ms | > 10 s |
| dense | 8 | > 10 s | > 10 s |
| lists | 4 | 3.1 ms | 6.7 ms |
| lists | 5 | 20.6 ms | 40.8 ms |
| lists | 6 | 235.0 ms | 351.0 ms |
| sparse | 16 | 2.5 ms | 5.2 ms |
| sparse | 32 | 9.8 ms | 20.2 ms |
| sparse | 64 | 44.8 ms | 86.1 ms |

`equal?(a, a)` stays under 1 ms everywhere. Full output: `bench_results.txt`.

Dense and lists grow by about ×10 and ×8 per equation; sparse grows polynomially.

## Cause: the same keys are checked again and again

`count_checks.exs` counts, on an instrumented `descr.ex` (`instrument.py`),
how often each key enters `seen` during `subtype?(a, b)` on the dense family:

| n | checks | distinct keys | worst key |
|---|---|---|---|
| 2 | 6 | 4 | 2 |
| 3 | 20 | 6 | 5 |
| 4 | 80 | 8 | 16 |
| 5 | 390 | 10 | 65 |
| 6 | 2282 | 12 | 326 |

There are only 2n distinct keys (n nodes, n tuple BDDs), but the number of
checks grows factorially: the same subproblems are solved again under
different `seen` sets. Algorithm 2 brings this down to about one check per
key, plus the checks redone after a rollback.
