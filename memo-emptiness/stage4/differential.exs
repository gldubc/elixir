# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2021 The Elixir Team

# Differential test: random types, including random recursive systems, checked
# by the memoized Module.Types.Descr and by Module.Types.DescrOld, a renamed
# copy of descr.ex before the memo (65879dd). Both work on the same descr
# representation, so types built once are given to both.
#
#     git show 65879dd:lib/elixir/lib/module/types/descr.ex |
#       sed -e 's/Module\.Types\.Descr\b/Module.Types.DescrOld/g' > /tmp/old/descr_old.ex
#     bin/elixirc -o /tmp/old/ebin /tmp/old/descr_old.ex
#     bin/elixir -pa /tmp/old/ebin memo-emptiness/stage4/differential.exs [seed] [iterations]
#
# Prints every disagreement with a reproducer, and a summary.

defmodule Differential do
  alias Module.Types.Descr, as: New
  alias Module.Types.DescrOld, as: Old

  @atoms [:a, :b, :c, nil]
  @keys [:x, :y, :z]

  ## Generator

  # A plain type, possibly using nodes from previously built systems.
  def type(depth, nodes) do
    cond do
      depth <= 0 -> base(nodes)
      true -> pick(depth, nodes, &type/2)
    end
  end

  defp base(nodes) do
    choices =
      [
        fn -> New.integer() end,
        fn -> New.float() end,
        fn -> New.binary() end,
        fn -> New.atom([Enum.random(@atoms)]) end,
        fn -> New.atom(Enum.take_random(@atoms, 2)) end,
        fn -> New.atom() end,
        fn -> New.empty_list() end,
        fn -> New.none() end,
        fn -> New.term() end
      ] ++ Enum.map(nodes, fn node -> fn -> node end end)

    Enum.random(choices).()
  end

  defp pick(depth, nodes, sub) do
    d = depth - 1

    case :rand.uniform(13) do
      1 -> New.bare_union(sub.(d, nodes), sub.(d, nodes))
      2 -> New.bare_intersection(sub.(d, nodes), sub.(d, nodes))
      3 -> New.bare_difference(sub.(d, nodes), sub.(d, nodes))
      4 -> New.bare_negation(sub.(d, nodes))
      5 -> New.tuple(for _ <- 1..:rand.uniform(3), do: sub.(d, nodes))
      6 -> New.open_tuple(for _ <- 1..:rand.uniform(2), do: sub.(d, nodes))
      7 -> New.list(sub.(d, nodes))
      8 -> New.non_empty_list(sub.(d, nodes), sub.(d, nodes))
      9 -> New.fun(for(_ <- 1..:rand.uniform(2), do: sub.(d, nodes)), sub.(d, nodes))
      10 -> New.closed_map(map_pairs(d, nodes, sub))
      11 -> New.open_map(map_pairs(d, nodes, sub))
      12 -> New.open_map([{New.to_domain_keys(New.atom()), sub.(d, nodes)}])
      13 -> base(nodes)
    end
  end

  defp map_pairs(d, nodes, sub) do
    for key <- Enum.take_random(@keys, :rand.uniform(2)),
        do: {key, {sub.(d, nodes), :rand.uniform(3) == 1}}
  end

  # A random system of 1..max equations. Variables only appear under a
  # constructor, so the equations are contractive.
  def system(max, nodes) do
    names = for i <- 1..:rand.uniform(max), do: :"x#{i}"
    eqs = Map.new(names, fn name -> {name, equation(3, names, nodes, false)} end)
    {eqs, New.recursive(eqs)}
  end

  defp equation(depth, names, nodes, guarded?) do
    if depth <= 0 do
      if guarded? and :rand.uniform(2) == 1,
        do: {:var, Enum.random(names)},
        else: base(nodes)
    else
      d = depth - 1
      g = fn -> equation(d, names, nodes, true) end
      u = fn -> equation(d, names, nodes, guarded?) end

      case :rand.uniform(12) do
        1 -> {:or, [u.(), u.()]}
        2 -> {:or, [atom_leaf(), g.() |> wrap_tuple()]}
        3 -> {:and, [u.(), u.()]}
        4 -> {:diff, u.(), u.()}
        5 -> {:tuple, [g.(), g.()]}
        6 -> {:tuple, [atom_leaf(), g.()]}
        7 -> {:list, g.()}
        8 -> {:non_empty_list, g.()}
        9 -> {:fun, [g.()], g.()}
        10 -> {:closed_map, [{Enum.random(@keys), {g.(), :rand.uniform(3) == 1}}]}
        11 -> {:open_map, [{Enum.random(@keys), {g.(), :rand.uniform(3) == 1}}]}
        12 -> {:or, [atom_leaf(), {:list, g.()}]}
      end
    end
  end

  defp atom_leaf, do: New.atom([Enum.random(@atoms)])
  defp wrap_tuple(term), do: {:tuple, [atom_leaf(), term]}

  ## Checks

  def check(label, fun_new, fun_old, timeout) do
    new = run(fun_new, timeout)
    old = run(fun_old, timeout)

    cond do
      new == old and is_boolean(new) -> :agree
      new == :timeout and old == :timeout -> :both_timeout
      new == :timeout -> {:new_timeout, label}
      old == :timeout -> {:old_timeout, label}
      true -> {:disagree, label, new, old}
    end
  end

  defp run(fun, timeout) do
    task =
      Task.async(fn ->
        try do
          fun.()
        rescue
          e -> {:error, Exception.message(e)}
        catch
          kind, value -> {kind, value}
        end
      end)

    case Task.yield(task, timeout) || Task.shutdown(task, :brutal_kill) do
      {:ok, value} -> value
      _ -> :timeout
    end
  end

  def iteration(timeout) do
    {eqs1, sys1} = system(3, [])
    {eqs2, sys2} = system(3, Map.values(sys1))
    nodes = Map.values(sys1) ++ Map.values(sys2)
    t1 = type(3, nodes)
    t2 = type(3, nodes)
    n1 = Enum.random(Map.values(sys1))
    n2 = Enum.random(Map.values(sys2))
    # A copy of sys1 with an extra, unused equation: a distinct but equal node.
    copy = New.recursive(Map.put(eqs1, :unused, New.term()))
    c1 = copy[Enum.random(Map.keys(eqs1))]

    pairs = [{t1, t2}, {n1, n2}, {t1, n1}, {n2, t2}, {n1, c1}, {c1, n1}]

    checks =
      for {a, b} <- pairs,
          {name, f} <- [subtype?: :subtype?, disjoint?: :disjoint?],
          do: {name, a, b, f}

    unary = for a <- [t1, t2, n1, n2], do: {:empty?, a}

    results =
      for {name, a, b, f} <- checks do
        check({name, a, b}, fn -> apply(New, f, [a, b]) end, fn -> apply(Old, f, [a, b]) end, timeout)
      end ++
        for {:empty?, a} <- unary do
          check({:empty?, a}, fn -> New.empty?(a) end, fn -> Old.empty?(a) end, timeout)
        end

    {results, {eqs1, eqs2}}
  end
end

[seed, iterations] =
  case System.argv() do
    [seed, iterations] -> [String.to_integer(seed), String.to_integer(iterations)]
    [seed] -> [String.to_integer(seed), 300]
    [] -> [1, 300]
  end

:rand.seed(:exsss, {seed, seed, seed})
timeout = 3_000

stats =
  Enum.reduce(1..iterations, %{}, fn i, stats ->
    {results, systems} = Differential.iteration(timeout)

    Enum.reduce(results, stats, fn
      :agree, stats ->
        Map.update(stats, :agree, 1, &(&1 + 1))

      :both_timeout, stats ->
        Map.update(stats, :both_timeout, 1, &(&1 + 1))

      {:disagree, label, new, old}, stats ->
        IO.puts("""
        DISAGREE (seed #{seed}, iteration #{i}): #{inspect(elem(label, 0))}
          new: #{inspect(new)}  old: #{inspect(old)}
          args: #{inspect(Tuple.delete_at(label, 0), limit: :infinity)}
          systems: #{inspect(systems, limit: :infinity)}
        """)

        Map.update(stats, :disagree, 1, &(&1 + 1))

      {kind, label}, stats ->
        IO.puts("#{kind} (seed #{seed}, iteration #{i}): #{inspect(elem(label, 0))}")
        Map.update(stats, kind, 1, &(&1 + 1))
    end)
  end)

IO.puts("SUMMARY seed=#{seed} iterations=#{iterations} #{inspect(stats)}")
