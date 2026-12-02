# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2021 The Elixir Team

# Copies descr.ex, replacing memo_check/3 with a version that counts which
# branch each call takes, in a :counters array stored in :persistent_term
# (shared by all processes, so it also works while compiling in parallel).
# For measurement only.
#
#     python3 memo-emptiness/stage3/instrument_memo.py lib/elixir/lib/module/types/descr.ex /tmp/instr3/descr.ex
#     bin/elixirc --ignore-module-conflict -o /tmp/instr3/ebin /tmp/instr3/descr.ex
#
# Then read the counters with Module.Types.Descr.__memo_stats__/0.
import sys

src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()

old_start = s.index("  defp memo_check(key, {trues, falses} = memo, check) do")
old_end = s.index("  defp memo_drop({result, _memo}), do: result")

new = '''  @memo_stats [:hit_false, :hit_true, :computed_true, :computed_false, :dropped_trues]

  def __memo_stats__ do
    ref = memo_stats_ref()
    Map.new(Enum.with_index(@memo_stats, 1), fn {name, i} -> {name, :counters.get(ref, i)} end)
  end

  defp memo_stats_ref do
    case :persistent_term.get(:descr_memo_stats, nil) do
      nil ->
        ref = :counters.new(length(@memo_stats), [:write_concurrency])
        :persistent_term.put(:descr_memo_stats, ref)
        ref

      ref ->
        ref
    end
  end

  defp memo_stat(index, n \\\\ 1), do: :counters.add(memo_stats_ref(), index, n)

  defp memo_check(key, {trues, falses} = memo, check) do
    cond do
      :erlang.is_map_key(key, falses) ->
        memo_stat(1)
        {false, memo}

      :erlang.is_map_key(key, trues) ->
        memo_stat(2)
        {true, memo}

      true ->
        case check.({Map.put(trues, key, true), falses}) do
          {true, memo} ->
            memo_stat(3)
            {true, memo}

          {false, {trues_now, falses}} ->
            memo_stat(4)
            # Results found empty since the key was assumed, now dropped
            # (the key itself is not counted).
            memo_stat(5, max(map_size(trues_now) - map_size(trues) - 1, 0))
            {false, {trues, Map.put(falses, key, true)}}
        end
    end
  end

'''
s = s[:old_start] + new + s[old_end:]
open(dst, 'w').write(s)
print("instrumented memo_check")
