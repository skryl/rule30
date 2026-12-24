# An instruction cycle that never runs out

Choose any nonempty cycle of the [ten commands](TWIN_GATED_WEST_EIGHT_COMMAND.md).
There is a periodic western background and a finite western patch
that run the cycle forever. The eastern input is an arbitrary finite
binary word, chosen independently. Its background is zero.
The controller, the contact and the entire growing register evolve
by ordinary Rule 30. Nothing is supplied after launch.

The cycle fixes the western background. This construction by itself
does not put every cycle on the same background. A fixed interpreter
would only need one cycle if it could use its data as instructions.
The operations here have a fixed order. The computed values depend
on data, and each operation takes the preceding result as its first
input. Interpreting an arbitrary program remains open.

[Schedule and background](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLoopCycle.lean) ·
[Complete orbit](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLoopOrbit.lean) ·
[Word growth](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLoopSize.lean) ·
[Compiler and replay](bobbin_relay_rail_twin_gated_west_eight_loop.py)

## The invariant

At tick 8t the contact is at site −t. The nine cells just west of
it contain the command at position t modulo the cycle length n.
Starting at the contact, read the eastern cells in order, low bit
first, as W. The next eastern word is

```text
H(x) = x XOR ((x >> 1) OR (x >> 2))
W'   = H^8(512 W + token)
```

The new low bit is the selected Boolean gate on the low eight bits
of W. Every step adds exactly nine bits to the length measured
through the highest one, counting zero as empty. At any known turn,
the eastern cells uniquely determine the original input and every
command executed so far. This last property proves retention.
An external inverse can recover that history. The mechanism for
using it as live data inside Rule 30 remains to be found.

## Why the west is periodic

1. Give each control state its own western sequence. Require the
   [eight-tick update](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLoopTurn.lean)
   to produce the next sequence, irrespective of the eastern row.
   Each step uses the same 17-cell header as the finite compiler.
2. The next unknown cell follows by left permutivity. To extend
   state q at position j, the required output in the following
   state is at position j − 9. Positions count westward from zero.
   [Strict decrease](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLoopLimit.lean)
   makes these simultaneous requirements consistent, including
   when the states form a cycle.
3. A [window of 16 cells](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLoopSpan.lean)
   per state suffices to extend **all** sequences by one place.
   For n states there are at most 2^(16n) joint windows. The
   [first repeated window](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLoopPeriod.lean)
   gives an effective period and cut for all states. Lean proves
   existence with cut plus period at most 2^(16n) + 1.
   This proof covers any fixed next-state map on finitely many
   states, including a lead-in followed by a cycle.

The independent compiler starts from just the nine token bits in
each phase. It computes the remaining cells together, without the
header table. Finding a short cycle can be expensive. The finite
bound gives a termination guarantee even for impractically large cycles.

## Examples

For commands 6 and 8 alternating, the compiler found a shared
421-cell lead and a period of 2,866. The first sixteen results
are `1000100010001000` for input zero and `1010101010100000`
for input 37. The west is identical on both rows. The first
eight results are the low cells at ticks 8, 16, …, 64.

| Cycle | Western lead | Period | Turns replayed per input |
| --- | ---: | ---: | ---: |
| 0, 1 | 350 | 2,866 | 256 |
| 4, 7 | 297 | 2,866 | 256 |
| 6, 8 | 421 | 2,866 | 256 |

Native AVX-512 replay checked both inputs in every row of the table.
Every sample included the western lead, one period, another 16 cells,
the full eastern register and 16 trailing zeros. The last eastern
word for input 37 held 2,310 bits. Inverting it recovered all 256
instructions and the initial word. All ten one-command cycles were
also replayed for 32 turns. Their periods were 65 for command 4 and
67 for the other nine. These measurements concern particular
encodings. The proof of indefinite execution is independent of them.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopSize
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_loop
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_loop --deep
```
