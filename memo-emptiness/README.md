# Memoized emptiness (Algorithm 2) on top of #16246

Working notes for adding Algorithm 2 of "Implementing Set-Theoretic Types"
(Laurent et al.) to the emptiness checks of `Module.Types.Descr`, on top of
[elixir-lang/elixir#16246](https://github.com/elixir-lang/elixir/pull/16246)
(branch `recursive-syntactic-equations`, head `65879dd`).

This folder is not meant to go upstream: it holds the plan, the benchmark
and the measurements, and is dropped before opening the upstream PR.

## Stages

0. Baseline and a benchmark that shows the problem — done, see `stage0/`.
1. Call-site map and design decisions — done, see `stage1/`.
2. Core of Algorithm 2 at the five key sites — done, see `stage2/`.
3. Lifecycle and edge cases: entry points, restarts, non-local exits — done, see `stage3/`.
4. Correctness tests, plus an adversarial review of the change — done, see `stage4/`.
5. Performance: rerun `stage0/bench.exs` and the full compile; compare memo variants — in progress, see `stage5/`.
6. Clean up and propose upstream.

## Decisions

- The memo is threaded through the emptiness functions and returned with
  their results. No process dictionary.
- Scope: one top-level check (`empty?/1`, `subtype?/2`, `disjoint?/2`, and
  the internal call sites that start from `@empty_memo`).
- The three restarts inside `phi_starter/4` (fast-path choice and function
  application) keep starting from a fresh memo, as they did from a fresh
  `seen`. Passing the memo to them is left for after Stage 5.
- The memo replaces the emptiness `seen`. It started as `{trues, falses}`
  (see `stage1/plan.md`). Since Stage 4, a failure rolls back the whole
  memo, as non-empty results can rely on assumptions too (some checks use
  emptiness negatively, see `stage4/notes.md`), so since Stage 5 it is a
  single map from keys to booleans, as in etylizer.
- `phi/5` and `phi_arguments/7` keep their local cache and return
  `{boolean, phi_cache, memo}`.
- Non-local exits (`throw(:empty)` in the map intersection helpers): go back
  to the memo at the `try` for now (option b). The map literal intersection
  helpers only read the memo, since their checks run in `fields_merge/3`
  callbacks.

## Running

From the repository root, after `make compile`:

    bin/elixir memo-emptiness/stage0/bench.exs [timeout_ms]

See `stage0/count_checks.exs` for counting repeated checks.
