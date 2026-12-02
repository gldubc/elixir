# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2021 The Elixir Team

# Counts how often each emptiness key enters `seen` during one subtype?/2 call.
#
# Needs an instrumented Module.Types.Descr, built from lib/elixir/lib/module/types/descr.ex
# by memo-emptiness/stage0/instrument.py:
#
#     python3 memo-emptiness/stage0/instrument.py lib/elixir/lib/module/types/descr.ex /tmp/instr/descr.ex
#     bin/elixirc --ignore-module-conflict -o /tmp/instr/ebin /tmp/instr/descr.ex
#     bin/elixir -pa /tmp/instr/ebin memo-emptiness/stage0/count_checks.exs

import Module.Types.Descr
v = fn i -> {:var, :"x#{i}"} end
tag = fn i, j -> atom([:"t#{i}_#{j}"]) end

dense = fn n ->
  Map.new(1..n, fn i ->
    {:"x#{i}", {:or, [atom([nil]) | for(j <- 1..n, do: {:tuple, [tag.(i, j), v.(j)]})]}}
  end)
end

for n <- 2..6 do
  eqs = dense.(n)
  a = recursive(eqs).x1
  b = recursive(Map.put(eqs, :unused, term())).x1
  for {k, _} <- :erlang.get(), match?({:descr_count, _}, k), do: :erlang.erase(k)
  true = subtype?(a, b)
  counts = for {{:descr_count, key}, c} <- :erlang.get(), do: {key, c}
  total = counts |> Enum.map(&elem(&1, 1)) |> Enum.sum()
  nodes = Enum.count(counts, fn {k, _} -> is_tuple(k) end)
  {_, maxc} = Enum.max_by(counts, &elem(&1, 1))

  IO.puts(
    "dense n=#{n} subtype?: #{total} checks over #{length(counts)} distinct keys (#{nodes} nodes), worst key checked #{maxc} times"
  )
end
