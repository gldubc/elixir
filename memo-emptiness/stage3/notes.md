# Stage 3 — lifecycle and edge cases

Audit of the memo threaded in Stage 2: where it starts, where it is
dropped, what happens on non-local exits, and where a check starts again
from an empty memo inside the recursion. Line numbers refer to `descr.ex`
at the Stage 3 commit.

Because the memo is an immutable value passed in and returned, nothing has
to be cleaned up: a throw or a raise simply discards the memo of the
frames it crosses, and the memo never outlives a top-level check. The
lifecycle questions of a process-dictionary memo (nesting depth, cleanup
on exceptions, leaking between checks) do not arise.

## Non-local exits

Every `throw` inside a function that carries the memo:

| throw | raised in | caught in | memo after the catch |
|---|---|---|---|
| `:empty` | `map_literal_intersection/6` and its `_closed` / `_open_closed` helpers | `map_line_intersection/3`, `opt_map_leaf_intersection/3`, `opt_map_eliminate_negations` | unchanged: these helpers only read the memo |
| `:closed` | `map_line_fields_empty?/7` | the `try` in the same `map_line_empty?/4` clause | the memo of the `try` (option b) |

`map_line_fields_empty?/7` is only called from that `try`, and nested
`map_line_empty?/4` calls have their own `try`, so a `:closed` never
crosses more than one `map_line_empty?/4`. Going back to the memo of the
`try` is sound: the falses kept are final, and the trues kept were found
before the `try`, so they cannot rely on assumptions made inside it.

The other throws and raises in `descr.ex` (`numberize`, `list_of_static`,
`map_to_list_static`, `map_widen_domains`, `tuple_literal_intersection`,
the `opt_*` eliminations, `recursive/1` validation) are raised and caught
outside the memo-carrying functions.

## Entry points

A fresh memo (`@empty_memo`) is created, and the memo dropped, by:

- public: `empty?/1`, `subtype?/2` (through `empty_difference_subtype?/2`),
  `disjoint?/2` (through `non_disjoint_intersection?/2`);
- wrappers for normalization, projection and printing: `map_empty?/1`,
  `tuple_empty?/1`, `tuple_line_elements_empty?/1`, `fun_line_empty?/2`,
  `init_map_line_empty?/3`, `tuple_line_empty?/3`,
  `map_literal_intersection/4`;
- direct calls: `args_difference/4` (`tuple_elements_meets/4`),
  `list_bdd_to_pos_dnf/1` (`non_empty_list_literals_intersection/2`),
  `map_bdd_to_dnf_remove_empty/1` and `map_bdd_to_dnf_with_empty/1`,
  `opt_map_leaf_intersection/3`.

The compiler's type checker flags any call that still passes a plain map
where the memo is expected (this is how the last `tuple_empty?(_, %{})`
was found in Stage 2).

## Restarts inside the recursion

Found by walking the call graph from every memo-carrying function to the
entry points above (a fourth hit, through `tuple_fill/2`, was a false
positive of the script). All three are in `phi_starter/4` and behave as
before the memo, which started them from an empty `seen`:

| from | to | what it decides |
|---|---|---|
| `phi_starter/4` | `apply_disjoint/2` → `empty?/1` | applies the positives on the fast path |
| `phi_starter/4` | `fun_apply_static/2` → `aux_apply` → `subtype?/2` | same, when domains are not disjoint |
| `disjoint_non_empty_domains?/3` | `all_disjoint_arguments?/1` → `disjoint?/2` | which fast path to take |

Stage 1 listed the first two; the third was missed. They are now
documented in a comment in `phi_starter/4`.

Kept as is. Passing the memo into them would let provisional results
(keys found empty under assumptions still in progress) choose the fast
path and compute the applied type. That should be sound by the same
coinductive argument as the rest of the check, but it changes behavior
rather than plumbing, so it is a separate decision, best taken with
Stage 5 numbers.

## How often each branch runs

`instrument_memo.py` builds a `descr.ex` whose `memo_check/3` counts its
branches in a `:counters` array shared by all processes.

| workload | answered from falses | answered from trues | computed, empty | computed, non-empty (rollback) | trues dropped by rollbacks |
|---|---|---|---|---|---|
| `module/types` tests (678) | 167,872 | 297 | 34,574 | 272,485 | 3,406 |
| compiling mix, ex_unit, iex, logger, eex (145 files) | 4,580 | 2 | 3,484 | 65,427 | 136 |

- Rollbacks happen on both workloads, so the rollback path is exercised.
- On real code, about 6% of key checks are answered from the memo; most
  keys are checked once and are non-empty. The memo pays off on recursive
  types (Stage 2), but on ordinary code its own cost matters: every
  non-empty key costs a closure, a lookup in both maps and a `Map.put` in
  `falses`. That is the first thing to measure in Stage 5.

Reproduce:

    python3 memo-emptiness/stage3/instrument_memo.py lib/elixir/lib/module/types/descr.ex /tmp/instr3/descr.ex
    bin/elixirc --ignore-module-conflict -o /tmp/instr3/ebin /tmp/instr3/descr.ex
    cd lib/elixir && ../../bin/elixir -pa /tmp/instr3/ebin -r test/elixir/test_helper.exs \
      -e 'ExUnit.after_suite(fn _ -> IO.inspect(Module.Types.Descr.__memo_stats__()) end)' \
      -pr 'test/elixir/module/types/*_test.exs'

## Code changes

None besides the comment in `phi_starter/4`.
