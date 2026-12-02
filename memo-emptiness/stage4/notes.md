# Stage 4 — correctness

Three independent checks of the Stage 2 memo, and the fix for the bug
they found.

## The bug

Stage 2 claimed that a key found non-empty stays non-empty without the
assumptions it was found under ("emptiness only grows with the
assumptions"), so `memo_check/3` rolled back `trues` on a failure but
kept `falses`. The claim is false in `descr.ex`, because some checks use
emptiness negatively: they skip a negative literal when its meet with the
positive one is empty, which can only make the line non-empty.

- `tuple_elements_meets/4` returns `:disjoint` when a meet is empty.
- `map_line_disjoint/6`, through `disjoint_seen?/3`, does the same for maps.

When that empty meet is an assumption still in progress (a node being
checked), the line is found non-empty only because of it. If the
assumption then fails, Stage 2 kept the non-empty result, and a later
query of the same key in the same top-level check reused it. The original
algorithm recomputed the key each time, so it was not affected.

The effect is a wrong "non-empty": `subtype?/2` and `disjoint?/2` return
`false` where they should return `true`, which would show up as spurious
type warnings. Neither reviewer found a case giving a wrong "empty".

### Fix

On failure, go back to the whole memo from when the key was assumed (both
`trues` and `falses`), then record the key as non-empty:

    {false, _memo} -> {false, {trues, Map.put(falses, key, true)}}

Every result left in the memo was then found under assumptions that still
stand. The comment above `@empty_memo` is corrected accordingly.

The alternative of checking the meets from a fresh memo, so the shortcuts
never read assumptions, does not terminate (tried by the soundness
reviewer: out of memory on its first reproducer).

## 1. Differential test

`differential.exs` generates random types, including random systems of up
to 3 recursive equations over tuples, lists, maps (with optional fields
and key domains) and functions, and asks `subtype?/2`, `disjoint?/2` and
`empty?/1` to the memoized `Descr` and to `Module.Types.DescrOld`, a
renamed copy of `descr.ex` at 65879dd. 16 checks per iteration, 300
iterations per seed, 3 s per check.

| build | seeds | checks | disagree | both time out |
|---|---|---|---|---|
| Stage 3 (b098627) | 2–7 | 28,800 | **1** (seed 2) | 4 |
| with the fix | 2–11 | 48,000 | 0 | 8 |

The disagreement: `subtype?(x3, x3')` on equal types (`x3'` is a copy of
`x3` with an extra unused equation), where
`x3 = %{x: {:b, term()} and not (:b or {:b, x3})}`: the memo answered
`false`. Logging every key the memo recorded as non-empty and checking
each from scratch with the original `Descr` pointed at the map
`x3 and not x3'`, recorded non-empty while it is empty.

## 2. Adversarial review

Two reviewers, each with its own brief, tried to invalidate the change
without seeing each other's work.

**Algorithm soundness.**
- Claim 1, non-empty results are final: **broken**, with two reproducers
  (tuples, and the same shape with closed maps).
- Claim 2, rollback is enough and the Φ cache stays local to one
  `phi_starter/4`: holds.
- Claim 3, the read-only map helpers and going back to the memo of the
  `try` on `:closed`: holds.
- Claim 4, no stale memo anywhere: holds.
- Its own random fuzzer (about 1,000 seeds) found nothing: the bug needs
  a failing assumption reached by a negative use through syntactic
  identity (`term() and x` is `x`), then the same key asked again.

**Code plumbing.**
- Found the same bug independently, with a third reproducer.
- Compared every function clause by clause, old against new: no change
  in meaning, short-circuit order, negation or branch.
- Memo threading: no stale or dropped memo.
- Entry points: every former `%{}` site converted, public functions still
  return booleans, nothing outside `descr.ex` affected.
- The `opt_*` `seen` is untouched.
- No new loops.
- 27,277 random seeds: 0 differences.

Both reviewers checked that the fix gives the original answers on their
reproducers.

## 3. Tests

New `describe "memoized emptiness"` in `recursive_test.exs`:

| test | what it covers |
|---|---|
| compares equivalent copies of a densely recursive system | the slowdown (dense, n = 8), plus a strict subtype |
| rolls back the results found under a failed assumption | a key found empty under an assumption that fails, then asked again |
| rolls back non-empty results found under a failed assumption | the bug: the differential case and the three reviewer reproducers |
| early exits in map checks | the `catch :closed` in `map_line_empty?/4` and the `throw(:empty)` of map intersections, each confirmed reached with a counting build |

Each test checked against broken builds:

| build | slowdown | rollback | non-empty rollback | early exits |
|---|---|---|---|---|
| with the fix | pass (0.3 s) | pass | pass | pass |
| Stage 3 (no rollback of non-empty) | pass | pass | **fail** | pass |
| no rollback at all (mutant) | pass | **fail** | **fail** | pass |
| base 65879dd (no memo) | **does not finish** in 250 s | pass | pass | pass |

## Results with the fix

- `module/types` suite: 682 passed (678 and the 4 new tests).
- `make test_stdlib`: 7847 passed, 1 skipped.
- Benchmark: dense, n = 8, `subtype?(a, b)`: 58 ms (44 ms in Stage 2); n = 16:
  2.5 s (2.9 s); sparse, n = 64, `equal?(a, b)`: 89 ms (116 ms); lists,
  n = 12, `equal?(a, b)`: 107 ms (114 ms). Rolling back the non-empty
  results costs little here; Stage 5 measures it properly.

## Running the differential test

    git show 65879dd:lib/elixir/lib/module/types/descr.ex |
      sed -e 's/Module\.Types\.Descr\b/Module.Types.DescrOld/g' > /tmp/old/descr_old.ex
    bin/elixirc -o /tmp/old/ebin /tmp/old/descr_old.ex
    bin/elixir -pa /tmp/old/ebin memo-emptiness/stage4/differential.exs SEED ITERATIONS
