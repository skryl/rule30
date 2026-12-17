# A stationary three-high receiver with a one-column input

A Rule 30 receiver reads site **17** twice on consecutive ordinary
ticks. The first bit carries data. The second indicates that the
receiver is still listening. This works on one orbit for every
eastern continuation and for any number of visits.

The [three-high test](../../track/triplet/README.md) recognizes the phase sequence
26, 23, 26 modulo 35. The [earlier receiver](../../track_chime/trio/README.md) took
two subslots to process one datum. Here one turn takes **1,048,576
ticks**. The same [rolling alarm](../../track_chime/beat/README.md) at site −884
announces a completed match forever.

**The sender is missing.** The sample is a cell of the receiver
orbit itself. The unbounded Queue still has a moving external reader.
We do not know how to make that Queue generate this stream in a single
Rule 30 orbit with fixed periodic exteriors. Universality remains open.

## Two consecutive samples at site 17

At turn n read the first bit at 1,048,576 n + 13,577 and the second
one tick later. The circuit keeps the match state internally.

| Readout | Meaning |
| --- | --- |
| 01 | Low. Keep the current state. |
| 11 | High. Apply the table at the current phase. |
| 00 | Already latched. Repeat the alarm. |

At offset zero the phase is the turn's start time modulo 35. States
0, 1 and 2 count the matched prefix. State 3 is permanent.

| Phase of high | From 0 | From 1 | From 2 |
| --- | --- | --- | --- |
| 26 | 1 | 1 | 3 |
| 23 | 0 | 2 | 0 |
| All other phases | 0 | 0 | 0 |

A second western program, `stutter`, changes just the phase-23 high
in state 2. It stays in state 2. Both programs use the same physical
gate and detector. The three-high equivalence below concerns the
standard table. [Slot](../../../Rule30/ForwardLoomB75DiagonalSlot.lean) also
accepts any fixed table on these four states and four phase classes
that keeps state 3 latched.

## How the input reaches the register

Each unlatched state exposes a different point on a single diagonal.
The first and last points are 33 sites and 33 ticks apart. The data
come from the actual cell there. Every cell farther east can be
arbitrary. The two possible outcomes for each active state are
distinct, and they preserve the same western continuation.

| State | Label | Tick in turn | Site | Label on low | Label on high |
| --- | --- | --- | --- | --- | --- |
| 0 | 5 | 12,974 | 202 | 12 | 10 |
| 1 | 6 | 12,996 | 224 | 13 | 6 |
| 2 | 9 | 13,007 | 235 | 14 | 8 |
| 3 | 4 | Bypass | — | 5 | 5 |

After 13,570 ticks every label has returned to the register at
site zero. Seven ticks later the same physical column reports the
selected data in all cases. An extra bypass from label 8 to label 11
is available for other tables. The rest of each turn consists of one
541,678-tick Apex Bridge and four 123,332-tick returns. The western
program repeats after 35 turns. Lean proves its exterior is ultimately
periodic.

The raw replay tests a **single common input pin**. Start with any of
the four register labels, zero-fill up to site 32, and put 535 or 663
at sites 33 through 44, low bit first. Keep the rest of the east blank.
Only site 40 changes. This changes 01 to 11 at the listening column
in all three live states. The latched state produces 00 both times.
The two settings are initial rows. These tests do not write to a
running orbit, and they do not establish independent control at
arbitrarily late turns.

## Alarm and source

The 379-probe or dense word at x = −884 matches exactly at
1,048,576 n + 15,679 when turn n begins latched. All other starts
are excluded, including those crossing a turn boundary. The exact
[response theorem](../../../Rule30/ForwardLoomB75DiagonalAlarm.lean) allows
a sender to stop when the second sample becomes zero.

[Track](../../../Rule30/ForwardLoomB75DiagonalTrack.lean) applies the existing
input-dependent constant delay. Every delayed high lands on an even
turn. If the input column carries precisely that pulse stream while
enabled, the alarm is equivalent to two-counter halting. This is a
conditional result about transmission. No control table encodes any
particular program's future high dates.

| Lean file | Result |
| --- | --- |
| [Cut](../../../Rule30/ForwardLoomB75DiagonalCut.lean) | Interrupt a receiver proof at one exposed cell and certify both outcomes |
| [Chart](../../../Rule30/ForwardLoomB75DiagonalChart.lean) | Three guarded prefixes and eight independent endings |
| [Gate](../../../Rule30/ForwardLoomB75DiagonalGate.lean) | Physical sites, dates and returned labels |
| [Line](../../../Rule30/ForwardLoomB75DiagonalLine.lean) | One-column data and enable bits |
| [Watch](../../../Rule30/ForwardLoomB75DiagonalWatch.lean) | Repeating western control and complete all-tick detector |
| [Trace](../../../Rule30/ForwardLoomB75DiagonalTrace.lean) | Reduction to the verified triplet criterion by a phase-preserving rescaling |

## Replay

```sh
make orbit_fast preload_fast
python -m research forward_loom_b75_diagonal
python -m research forward_loom_b75_diagonal --full --state 2 --phase 26
python -m research forward_loom_b75_diagonal --full --state 2 --phase 23 --stutter
B75_DIAGONAL_FULL=1 python -m unittest discover -s tests -p test_forward_loom_b75_diagonal.py
```

The short replay verifies the gate and the column pair. A full run
also checks every alarm probe, the Bridge output, final register and
restored western prefix.
