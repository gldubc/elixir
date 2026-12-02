# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2021 The Elixir Team

# Stage 0 baseline: emptiness on two distinct but equivalent recursive systems.
#
# Usage: bin/elixir memo-emptiness/stage0/bench.exs [timeout_ms]
#
# Nodes built from identical equations are identical in #16246, so the second
# copy gets an extra, unused equation, which changes its key but not its meaning.

import Module.Types.Descr

timeout = String.to_integer(List.first(System.argv()) || "20000")

run = fn label, f ->
  task =
    Task.async(fn ->
      Process.flag(:max_heap_size, %{size: 100_000_000, kill: true, error_logger: false})
      :timer.tc(f)
    end)

  result =
    case Task.yield(task, timeout) || Task.shutdown(task, :brutal_kill) do
      {:ok, {us, value}} -> "#{inspect(value)} in #{Float.round(us / 1000, 1)} ms"
      {:exit, reason} -> "EXIT #{inspect(reason)}"
      nil -> "TIMEOUT (> #{timeout} ms)"
    end

  IO.puts(String.pad_trailing(label, 44) <> result)
end

Process.flag(:trap_exit, true)

v = fn i -> {:var, :"x#{i}"} end
tag = fn i, j -> atom([:"t#{i}_#{j}"]) end

# Family A, dense: x_i = nil or {t_ij, x_j} for every j in 1..n.
dense = fn n ->
  Map.new(1..n, fn i ->
    {:"x#{i}", {:or, [atom([nil]) | for(j <- 1..n, do: {:tuple, [tag.(i, j), v.(j)]})]}}
  end)
end

# Family B, sparse: x_i = nil or {a_i, x_(i+1)} or {b_i, x_1}, a cycle with back edges.
sparse = fn n ->
  Map.new(1..n, fn i ->
    next = if i == n, do: 1, else: i + 1

    {:"x#{i}",
     {:or, [atom([nil]), {:tuple, [tag.(i, :a), v.(next)]}, {:tuple, [tag.(i, :b), v.(1)]}]}}
  end)
end

# Family C, dense through lists: x_i = [x_j for every j] or nil.
lists = fn n ->
  Map.new(1..n, fn i ->
    {:"x#{i}",
     {:or, [atom([nil]), {:list, {:or, for(j <- 1..n, do: {:tuple, [tag.(i, j), v.(j)]})}}]}}
  end)
end

copies = fn eqs ->
  a = recursive(eqs).x1
  b = recursive(Map.put(eqs, :unused, term())).x1
  {a, b}
end

IO.puts("OTP #{System.otp_release()}, timeout #{timeout} ms\n")

for {name, family, sizes} <- [
      {"dense", dense, [2, 3, 4, 5, 6, 7, 8]},
      {"sparse", sparse, [4, 8, 16, 32, 64]},
      {"lists", lists, [2, 3, 4, 5, 6]}
    ],
    n <- sizes do
  run.("#{name} n=#{n} equal?(a, b)", fn ->
    {a, b} = copies.(family.(n))
    equal?(a, b)
  end)

  run.("#{name} n=#{n} subtype?(a, b)", fn ->
    {a, b} = copies.(family.(n))
    subtype?(a, b)
  end)

  run.("#{name} n=#{n} equal?(a, a)", fn ->
    {a, _} = copies.(family.(n))
    equal?(a, a)
  end)
end
