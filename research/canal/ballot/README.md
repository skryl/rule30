# How late can an exact Canal vote be generated?

The three-pin [Poll](../../watch_head_canal/poll/README.md) can appear after at
most **five quiet ticks** at an intact station when the vote accepts.
Even the first 90 of the 288 required eastern sites enforce these
limits. There is no assumption on the initial eastern half-line.

Let the station be d. Begin with the ordinary Canal medium through d
at any phase. Keep the pair at d,d+1 free of `01` for T ticks. At T
require the nominal phase-11 header with just the indicated flips.
Mask digits refer to d+24, d+30 and d+41 in this order.

| Flips | Last possible T | First `01` at d for the extremal seed | First `01` at d−41 |
|---|---:|---:|---:|
| 110 | 4 | 160 | 289 |
| 101 | 3 | 159 | 288 |
| 011 | 5 | 161 | 290 |
| 111 | 4 | 160 | 289 |

For the five-tick example, start with the two-sided Canal field at
phase 6. Flip the following eleven offsets from d and run ordinary
Rule 30.

```
9  13  15  17  23  25  28  29  30  34  36
```

The whole row five ticks later is the phase-11 field with only
offsets 30 and 41 changed. At d−41 the normalized packet is
`0x0adb`. Further stations cost 129 ticks each. At d = 533n
the same delivery drives the [Thirteen queue](../../watch_head_canal/meter_thirteen/README.md).
The equality with the nominal input covers the full run after loading.

## Earliest one-bit intervention

Take two initially identical western fields and allow one changed cell.
If both histories stay quiet through the ticks before T and both reach
exact vote headers at T, opposite vote outcomes require **T ≤ 1**.

One tick is possible. At phase 10 flip offset 29. Independently choose
whether to flip offset 40. One tick later those differences have moved
to 30 and 41 respectively, without any other change relative to the new
phase. Changing only offset 40 at the start exchanges permanent silence
and first `01` at tick 157. A one-bit intervention after a quiet prefix
has the same bound, applied from the time of the intervention.

## Why the bound holds

For each candidate output the [backward Rule 30 equation](../ancestry/README.md)
has only four possibilities for the two unknown eastern boundary bits.
The station clock and the absence of `01` discard inadmissible choices.
All surviving choices give identical lower prefixes of lengths
87, 80, 74, 65, 57 and 48 at successive steps back from 90.
Each positive vote runs out of predecessors by the sixth step.
For any surviving positive and negative pair at the same distance
two or more, two different cells in the forced parts already disagree.

The proof concerns an **exact** Poll entrance following an intact quiet
history. A different entrance, a sender assembled without an earlier
intact wall, or a direct physical return is outside the bound. The
explicit witnesses have finite preparation times. They do not supply
an unbounded runtime halt signal.

## Checks

```sh
lake build Rule30.CanalBallotSupply
python -m unittest discover -s tests -p test_canal_ballot.py
python -m research canal_ballot 011 5
```

Under `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot`,
`forced`, `deadline` and `short` give the prefix and timing bounds.
`separated` and `single` handle changed inputs. `advance`, `history`,
`delivery`, `sharp`, `queue`, `pair` and `oneTick` construct and verify
the witnesses. Kernel checks cover the predecessor tables and the
forward evolution. Python separately reconstructs the prefixes and
replays exact finite light cones.
