# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2021 The Elixir Team

# Lists the functions of descr.ex that take the emptiness `seen` (a head
# ending in `seen)`, excluding the opt_* family, whose `seen` is a different
# one), with their first line, number of clauses, number of lines combining
# such calls with and/or/not, :lists.*, Enum, with, case or if, and callers.
#
#     python3 memo-emptiness/stage1/inventory.py lib/elixir/lib/module/types/descr.ex
#
# Approximate: a few functions take `seen` in another position
# (tuple_elements_empty?, map_line_fields_empty_recur?,
# non_disjoint_intersection?) and are added by hand in plan.md.
import re, sys

src = open(sys.argv[1]).read().split('\n')
defre = re.compile(r'^\s+(defp?) ([a-z_0-9?!]+)\(')

owner, cur = [], None
for line in src:
    m = defre.match(line)
    cur = m.group(2) if m else cur
    owner.append(cur)

emp, first = set(), {}
for i, line in enumerate(src):
    m = defre.match(line)
    if m and re.search(r'\bseen\)', line) and not m.group(2).startswith(('opt_', 'field_opt_')):
        emp.add(m.group(2))
        first.setdefault(m.group(2), i + 1)

callre = re.compile(r'(?<![a-z_])(' + '|'.join(re.escape(n) for n in sorted(emp, key=len, reverse=True)) + r')\(')
combre = re.compile(r'\b(and|or|not)\b|:lists\.(any|all|filter)|Enum\.|with |case |if ')

print("EMPTINESS FUNCTIONS (take the emptiness seen):", len(emp))
for n in sorted(emp, key=lambda n: first[n]):
    body = [i for i in range(len(src)) if owner[i] == n]
    comb = sum(1 for i in body if callre.search(src[i]) and combre.search(src[i]))
    clauses = sum(1 for i in body if (m := defre.match(src[i])) and m.group(2) == n)
    callers = sorted({owner[i] for i in range(len(src))
                      if owner[i] != n and n in [m.group(1) for m in callre.finditer(src[i])]})
    print(f"  {n:38} @{first[n]:<5} clauses={clauses:<2} lines_combining_calls={comb:<3} callers={','.join(callers)}")
