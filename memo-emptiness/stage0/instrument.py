# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2021 The Elixir Team

# Copies descr.ex, adding a process-dictionary counter wherever a key is put
# into the emptiness seen map. For measurement only.
import re, sys

src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()

def rep(m):
    indent, key = m.group(1), m.group(2)
    return (f"{indent}seen = Map.put(seen, {key}, true)\n"
            f"{indent}__count = :erlang.get({{:descr_count, {key}}}); "
            f":erlang.put({{:descr_count, {key}}}, if(__count == :undefined, do: 1, else: __count + 1))\n")

s, n = re.subn(r'( +)seen = Map\.put\(seen, (node|key), true\)\n', rep, s)
open(dst, 'w').write(s)
print("instrumented sites:", n)
