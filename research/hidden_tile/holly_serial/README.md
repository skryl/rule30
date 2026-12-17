# An arbitrary input stream with a fixed final alarm

[Machine.decides](../../../Rule30/HiddenTileHollySerialMachine.lean) realizes
**every eight-state binary finite automaton** on ordinary Rule 30.
The input can be any finite length. All machines and inputs share
a period-101 western background, a blank eastern background and one
fixed detector. A single finite initial patch changes. No further
commands are supplied at runtime.

Each input bit selects one of the two transition tables. The
compiler places the resulting sequence of tables and one final
acceptance test in the initial row. It never evaluates a prefix
state to choose a command. All eight possible current states
use the same sequence of tables. The source bits are encoded
in the western control region. They are not single-cell switches.

At tick 69,537k, sites 4, 6 and 7 contain the state after the
first k bits, with weights 4, 2 and 1. This holds for every prefix
including the empty string. The acceptance test then sends an
accepting state to 4 and every other state to 0. The final launch
has an uninterrupted period-101 field to its west. The last packet
is free to travel east indefinitely.

## Distinguishing an answer from an intermediate mark

A launch starts 965 ticks after each register read. State 4 causes
site −850 to miss its high 326 ticks after launch. This can happen
many times while reading input. The [short detector](../holly_six/README.md)
identifies every such mark.

The [final detector](../../../Rule30/HiddenTileHollySerialEnd.lean) checks
a longer fixed word. Its only possible start time on inputs of
length n is **69,537(n+1) + 965**. The word occurs exactly once on
acceptance and never on rejection, even if earlier states include
4. There are two ways to observe the result.

| Observation | Fixed location | Size |
| --- | --- | --- |
| One row at the start time | −70,324 through −483 | 69,842 sites |
| Consecutive ticks beginning at the start time | −850 | 69,475 ticks |

The single-column word starts with the short mark. At offset 69,474
it needs a high. Every intermediate launch has a following turn,
and that offset is tick 902 of the next turn. Its blank spacer
forces a low. The final launch has no such reset. The spatial word
forces the entire column word by Rule 30 propagation. Conversely,
the accepted final packet has exactly that spatial word.
[Loaded.recovered](../../../Rule30/HiddenTileHollySerial.lean) proves the
clock repeats every 101 ticks forever after the final pulse.

## A concrete test

Count ones modulo eight and accept residue one. State 4 represents
residue zero so every run deliberately begins with a mark.

| Input | Register at ticks 0, 69,537, 139,074 | Missing highs | Final word starts |
| --- | --- | --- | --- |
| 0 | 100 → 100 → 000 | 1,291 and 70,828 | Never |
| 1 | 100 → 101 → 100 | 1,291 and 140,365 | 140,039 |

~~~sh
make preload_fast orbit_fast
python3 -m research hidden_tile_holly_serial 0 --full
python3 -m research hidden_tile_holly_serial 1
python3 -m unittest discover -s tests -p test_hidden_tile_holly_serial.py -v
lake build Rule30.HiddenTileHollySerialMachine
~~~

The [replay](hidden_tile_holly_serial.py) scans all complete vertical
windows through two additional clock periods, samples the spatial
word at each launch and compares every register read to the source.
By default it constructs only the suffix of the initial row needed
for the exact light cone. Use `--full` to construct the entire
patch and check an extra period of the western exterior.

## Why a finite patch suffices

[Loaded.exterior](../../../Rule30/HiddenTileHollySerialTail.lean) starts from
the known stock west of the final packet. It traces five repeating
synchronizing triples backward through any number of ticks. For a
last launch at tick T, all cells west of
−963 + 10T − 101⌊T/5⌋ already have the fixed stock phase indexed
outward from that boundary. The [encoder](../../../Rule30/HiddenTileHollySerialCode.lean)
fills the finite patch through site 10. For m arbitrary three-bit
updates the patch uses at most 10,817 + 709,278m sites.

This scales input length and the number of physical rewrites.
The working register still holds three bits. Successive input
commands are fixed at initialization. A general cyclic tag queue
also needs space for an unbounded number of independently written
symbols that will be reread later. Universality remains open.
