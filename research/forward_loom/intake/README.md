# A returning bit becomes a queue item

A [Bend](../bend/README.md) sends a signal four sites west
and brings it back twice in succession. This receiver uses the
second western write in two ways. The ordinary readback still
occurs four ticks later. The same write also becomes the new bit
of an [Ivy station](../../hidden_tile/ivy_fifo/README.md). The old bit moves
to the other slot. Both slots then return to the same addresses
every **194945 ticks**.

For one family of cyclic tag programs the old item is a one.
Receiving a one adds a second one. Receiving a zero leaves just
the old item. The two runs execute the same sequence of copy
instructions. When one item is deleted, the first run has a
reserve and the second empties. A five-sample test at site zero
detects exhaustion on the actual Rule 30 orbit.

## The physical write

Use n ≥ 0 and let T = 68(n+2)+9 and U = T+27. The coordinates
here put the alarm at site zero, adding 16876 to the coordinates
of the original Bend. The incoming bit b is one initial switch at
16876+10(n+2)+2. The old bit q is independently prepared.

| Tick | Site | Reading |
|---|---:|---|
| T | 16876 | complement of b |
| T+6 | 16872 | complement of b |
| T+10 | 16876 | complement of b returns |
| T+10 | 16872 | b |
| T+16 | 16863 | complement of q |
| T+16 | 16868 | b, the western write |
| T+20 | 16872 | b returns |
| U | 16860 | q |
| U | 16863 | b |

The [receiver](../../../Rule30/ForwardLoomBendIntake.lean) occupies sites
16845 through 16867 at T+16. Its two words are 0x340df5 and
0x300df5, low bit first. They differ only at 16863. For either
word the cell at 16868 is free, and so is the entire row to its
east. Eleven ticks give an eight-cell packet at 16856. The
[proof of installation](../../../Rule30/ForwardLoomBendInstall.lean)
also recovers the entire prescribed western program at that tick.

In diagnostic runs, replacing the single cell at 16868 sets both
the readback at 16872 and the new item at 16863. Independently
replacing 16863 at the same time changes the old item only.
[Refresh](../../../Rule30/ForwardLoomBendRefresh.lean) proves the full
station still runs after both replacements. Ordinary runs have
no interventions.

## A cyclic tag experiment

[Queue](../../../Rule30/ForwardLoomBendQueue.lean) proves the ordinary
cyclic tag step for every trajectory staying in the four-tape
alphabet ε, 01, 1 and 11. The tape at turn k is read at 16860
and 16863 at U + 194945k. The actual child at 1733 another
16075 ticks later determines whether the appendant is added to
the remaining tail.

Consider m ≥ 0 copies of the instruction 1, then ε, then 11,
cycling forever. With q = 1, b = 1 the tape starts at 11,
keeps two items through all m copies, drops to 1 and regains 11.
The full site-zero waveform repeats every 194945(m+2) ticks
from U onward. With q = 1, b = 0 the tape starts at 1 and empties
at turn m+1. A [fixed finite patch](../../../Rule30/ForwardLoomBendPatch.lean)
between common periodic tails realizes both runs, with one
differing initial cell. The tails can depend on n and the program.

## An alarm with no startup cue

Compare site zero at the following three pairs of offsets from
any tick t. Require a mismatch in **all three**.

| Earlier | Later | Purpose |
|---:|---:|---|
| 0 | 101 | Candidate break in the station clock |
| 0 | 884 | Exclude the approaching carrier |
| 152905 | 153006 | Check the end of the quiet interval |

There are five distinct samples. An observer can report the
result at t+153006. [Listen](../../../Rule30/ForwardLoomBendListen.lean)
proves a match exactly at t = U + 194945k + 24616 when the
station is empty at turn k. For the program above, this means
b = 0 and k ≥ m+1. The proof covers the entire approach. Far
before startup the carrier repeats every 442 ticks, so the
second comparison fails. Closer to startup the final comparison
falls inside the first quiet interval. No counter, phase signal,
end date or source simulation enters the test.

## Reproduce

~~~sh
lake build Rule30.ForwardLoomBendPatch
make orbit_fast preload_fast
python3 -m research forward_loom_intake 3 --controls
python3 -m unittest discover -s tests -p test_forward_loom_intake.py
~~~

The fast replay checks the transfer, the whole first ten-command
map and a user-selectable western suffix. It stops there. Lean
covers the infinite continuation and the alarm.

## Scope

This receiver captures one returning bit at startup. The fixed
station can then run forever. A reusable input port for later
arrivals, preservation of arbitrarily many independent unread
items, and an unrestricted cyclic tag construction remain open.
