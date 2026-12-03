# Stage 5 — performance

## Step 1: a single map for the memo

Since Stage 4, a failure rolls back the whole memo, so `trues` and `falses`
always move together and the pair has no reason to exist. The memo is now
one map from keys to booleans: `true` while a key is checked and once it is
found empty, `false` once it is found non-empty. On failure, the memo from
when the key was assumed is returned with the key set to `false`.

This is the scheme of etylizer (`ty_node:is_empty/2`, "the caching variant
of the recursive system chapter" of Frisch's PhD thesis), which also rolls
back everything found during a failed check. sstt instead keeps non-empty
results as definitive (`Bttable`), which requires every shortcut of its
decision procedure to be monotonic in the hypotheses; Elixir's shortcuts in
`tuple_elements_meets/4` and `map_line_disjoint/6` are not (see
`stage4/notes.md`).

### Is keeping non-empty results across a failure worth it?

Measured before choosing, with two counting builds that differ only in the
failure branch:

| | keep non-empty results | roll them back |
|---|---|---|
| type tests: answered from non-empty results | 168,437 | 148,788 (−12%) |
| type tests: non-empty results computed | 274,899 | 298,261 (+8.5%) |
| compiling 5 apps: answered from non-empty results | 4,580 | 4,396 (−4%) |
| compiling 5 apps: non-empty results computed | 65,427 | 65,611 (+0.3%) |

The memo only lives for one top-level check, so a result found inside a
failed check is rarely needed again before the memo is dropped.

### Checks

- `module/types` suite: 682 passed. `make test_stdlib`: 7847 passed, 1 skipped.
- Differential test (seeds 2–11, 300 iterations each): 48,000 checks
  agree, 8 time out on both builds, as with the two maps.
- Stage 4 tests run on their own: 4 passed.

### Timings, single map against the two maps of Stage 4

Medians of 3 runs, two rounds; this machine is noisy (the same build
varies by up to 20% between rounds).

| check | two maps | single map |
|---|---|---|
| dense, n = 8, `subtype?(a, b)` | 51–56 ms | 51–75 ms |
| dense, n = 12, `equal?(a, b)` | 1005 ms | 984–1027 ms |
| dense, n = 16, `subtype?(a, b)` | 2.55 s | 2.55 s |
| lists, n = 12, `equal?(a, b)` | 108–132 ms | **157–280 ms** |
| sparse, n = 64, `equal?(a, b)` | 100–116 ms | 95–168 ms |
| compiling 5 apps | 7.7–8.8 s | 7.9–8.6 s |
| `module/types` tests | 13.2 s | 13.0 s |

No difference on real code. The lists case is slower because of the size
of the map, not the scheme: measured during `lists 12`, the single memo
holds 41 keys on average (max 48), against about 21 in each of the two
maps. Above 32 keys, Erlang maps switch from a sorted array to a hash trie,
and a hash trie hashes the whole key on every lookup and insertion. Our
keys are whole BDDs or nodes with their `env`, so hashing them is costly,
while comparisons in a sorted array usually stop at the first difference.
The two maps were faster there only because each stayed under 32 keys.

Two variants confirm it: hashing the key first (`{phash2(key), key}`) is
slower everywhere (lists 12: 228–270 ms), and forcing the hash trie from the
start with 33 dummy keys does not bring lists back (168–205 ms).

The cost of hashing large keys is the next thing to look at: a cheaper
identity for keys would help both the memo and the existing `seen`-style
lookups.
