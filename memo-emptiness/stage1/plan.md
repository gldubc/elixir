# Stage 1 — call-site map and edit list

Line numbers refer to `lib/elixir/lib/module/types/descr.ex` at `65879dd`.
`inventory.txt` is produced by `inventory.py`: every function that takes the
emptiness `seen`, its number of clauses, and its callers.

## Two different `seen`s

- **Emptiness `seen`** (in scope): its keys are recursive nodes
  `{key, name, env}` (in `empty_seen?/2`) and `[kind | bdd]` from
  `empty_bdd_seen_key/2`, where kind is `:list`, `:map`, `:tuple` or a
  function arity.
- **`opt_*` `seen`** (out of scope): its keys are `{op, bdd1, bdd2}`
  (`opt_bdd_seen/4`) and only guarantee termination of the optimized set
  operations. When they reach an emptiness check they pass a fresh `%{}`
  (e.g. `opt_map_leaf_intersection/3`, @8158).

## The memo

`memo = {trues, falses}`, threaded in and returned. It replaces the emptiness `seen`.

- Entering key K: if K is in `falses`, the result is false; if K is in
  `trues`, it is true (an assumption still in progress, or a result).
  Otherwise check K with `trues` extended with K.
- The check fails: return `{trues_at_entry, falses_now + K}`. Going back to
  the `trues` of the entry is Algorithm 2's rollback of every true result
  recorded since K was assumed; false results are kept, as emptiness is
  monotone in the assumptions.
- The check succeeds: return `{trues_now, falses_now}` (K is in `trues_now`).
- `trues` contains every key of the current `seen`, which is why it replaces it.

Maps are immutable, so the rollback costs nothing and needs no log. A miss
costs two lookups instead of one; whether a single map that forgets false
results on rollback is faster is measured in Stage 5. Hashing and comparing
large keys (whole BDDs, nodes with their `env`) likely dominates either way.

## A. Key sites, where Algorithm 2 lives — 5

| function | line |
|---|---|
| `empty_seen?/2`, node clause | 812 |
| `fun_empty?/2` | 2385 |
| `list_empty?/2` | 3111 |
| `map_empty?/2` | 5450 |
| `tuple_empty?/2` | 6218 |

## B. Functions that return the memo — about 46

Return `{boolean, memo}`: `empty_seen?`, `empty_key?`, `subtype_seen?`,
`empty_difference_subtype?`, `iterator_empty_difference_subtype?`,
`fun_empty?`, `fun_line_empty?`, `phi_starter`, `disjoint_non_empty_domains?`,
`all_non_empty_arguments?`, `list_empty?`, `list_line_empty?`,
`list_line_negs_empty?`, `map_bdd_empty?`, `map_empty?`,
`init_map_line_empty?`, `map_line_empty?`, `map_line_disjoint`,
`map_line_meet_empty?`, `map_line_fields_empty?`, `map_line_fields_pos_empty?`,
`map_line_fields_neg_empty?`, `map_line_fields_empty_recur?`,
`map_check_domain_keys?`, `field_empty_seen?`, `tuple_bdd_empty?`,
`tuple_line_empty_seen?`, `tuple_line_elements_empty?`, `tuple_empty?`,
`tuple_line_empty?`, `tuple_elements_empty?`, `tuple_empty_arity?`,
`tuple_empty_sizes?`, `non_disjoint_intersection?`,
`iterator_non_disjoint_intersection?`, `disjoint_seen?`.

Return `{value, memo}`, since they build types or lines:
`non_empty_list_literals_intersection`, `map_literal_intersection` (with
`_closed` and `_open_closed`), `map_domain_intersection` (with `_fields`),
`map_bdd_to_dnf`, `map_line_intersection`, `tuple_elements_meets`.

`phi/5` and `phi_arguments/7` return `{boolean, phi_cache, memo}`. The Φ
cache stays local to `phi_starter/4`, created there and dropped when it returns.

## C. Short-circuit rewrites — about 50 lines

`and` / `or` / `not` chains and `:lists.any/all/filter` over calls that now
return the memo become explicit loops or small helpers (e.g. `memo_all/3`,
`memo_any/3`).

## D. Entry points: fresh memo, result memo dropped

- Public: `empty?/1` (@807–808); `subtype?/2` through `subtype_static?` and
  `empty_difference_subtype?`; `disjoint?/2` through
  `non_disjoint_intersection?/2` (default `%{}`, @7703).
- Normalization and projection code passing `%{}`: 2349, 2408, 3689, 3904,
  3909, 4105, 4129, 4139, 5461, 6230, 6454, 6472, 6590, 6606, 6671, 6681,
  6731, 6786, and `list_bdd_to_pos_dnf` (@2950), `map_leaf_empty?`,
  `tuple_fetch_leaf`, `args_difference`.
- Helpers shared with these callers keep a wrapper without a memo.

## E. Non-local exits

The map intersection helpers throw `:empty` from inside a `fields_merge/3`
callback (@3699, 3748, 3827, 3880), caught by `map_line_intersection/3`
(@3960) and `opt_map_leaf_intersection/3` (@8158).

**Decision: option (b) first.** At the catch, go back to the memo of the
`try`. Forgetting cached results is sound and only loses work. Option (a),
a `fields_merge` variant that threads the memo and `throw({:empty, memo})`,
only if Stage 5 shows it matters.

## F. Restarts inside the recursion

Within the emptiness recursion, the `bare_*` set operations are structural
and never check emptiness, and constructors used by `rec_eval` do not either.
The only fresh restarts are the fast paths of `phi_starter/4`:
`apply_disjoint` (`empty?` @2264) and `fun_apply_static` → `aux_apply`
(`subtype?` @2299, 2338; `product_difference` `empty?` @2367). They start a
fresh memo for now.

Note: `tuple_line_empty?/3` (@6230) and `init_map_line_empty?/3` (@5461),
which also start from `%{}`, are called from normalization, not from inside
the emptiness recursion.
