# A launch veto at an unknown Track warning rank

[Cantor.certified](../../../Rule30/QueueDialCantorResult.lean) connects a genuine
writing head of the eight-phase Track execution to a fixed Rule 30
receiver. Give the installer a compiled input and any finite quota `h`.
No stopping rank or success bit is supplied. Watch only cell 2 for two
consecutive zeroes, from tick zero.

* The report occurs exactly when the compiled queue first empties by
  command `h + 30`. Otherwise the station stays quiet forever.
* On every success an actual command `j ≤ h` contains the phase-two warning
  `1000000000`. At this launch one cell is simultaneously the moving head
  tap and a veto point for the later report. The queue has already
  consumed at least the full length of the input.
* Clearing just that cell as a diagnostic removes every high-head parse
  there, reverses a later reading on the active tap, disrupts subsequent
  parses in all 143 copies for that rank, and keeps cell 2 quiet forever.
  The detector makes no edits. These are separate perturbed orbits.

The detector still uses the [Quota](../quota/README.md) comparison of
literal input copies. Every candidate rank has a high veto cell, including
on misses. Only a genuine ten-cell command arrives on schedule. The gate
does not yet tell whether a tap belongs to such a command by reading that
cell alone. The construction also requires a new installation for larger
quotas. It leaves unsolved the autonomous relay of an unbounded live halt.

## Why the dates line up

[Scaled](../../../Rule30/QueueDialCantorScaled.lean) lets a moving clock advance
by a dyadic factor with a prescribed initial delay. The new clock's rank
`k` tap is the old rank `k + b` tap, for slowdown exponent `b`.
[Calendar](../../../Rule30/QueueDialCantorCalendar.lean) and
[Run](../../../Rule30/QueueDialCantorRun.lean) use a disjoint literal program and
tape for each rank `j ≤ h` and phase `0 ≤ t < 143`. All these copies run
on one Rule 30 orbit. Each has its own unique parse and move at every
live command. They all use the same period `R`, determined by the
program, input length and quota.

Let `H = 5 · 2^(h+30)`, `S = R H`, and `a(k,v) = 2^k (2 body(v) + 5)`.
The date for command `k` with tape `v` on copy `(j,t)` is

```
143 j + t + R (H − 2053 · 2^j + a(k,v)).
```

At command `j` this equals `S + 143 j + t` precisely when the tape is
`1000000000`. [Source](../../../Rule30/QueueDialCantorSource.lean) proves a
phase-two warning then appends `10000000`, taking `524289 R · 2^j` ticks.
Its genuine empty command follows 30 commands later, before the report.
[Signal](../../../Rule30/QueueDialCantorSignal.lean) bounds the distance to the
carrier. [Veto](../../../Rule30/QueueDialCantorVeto.lean) chooses the unique phase
with a bare phase-34 high at the tap. [Cross](../../../Rule30/QueueDialCantorCross.lean)
places the returning high on that very ray during the append.

[Twin](../../../Rule30/QueueDialCantorTwin.lean) proves that the identical tail
with a low head appears as a valid off-path parse `2 R · 2^j` ticks
earlier on the same orbit. The veto tap is the rightmost distinction
between the two rows. The single diagnostic change reproduces the low
reference from that tap eastward. It need not reproduce the full low row.

## Check

```sh
lake build Rule30.QueueDialCantorResult
python3 -m unittest discover -s tests -p test_queue_dial_cantor.py
python3 -m research queue_dial_cantor
```

The script calculates the calendar in factored units and compares against
a forward queue. The raw examples distinguish arbitrary Track inputs
from inputs satisfying `Track.Approaches`. With program `0`, raw word
`0` has both the rank-10 warning and its rank-30 echo. Raw word `1`
has only the echo. The compiled-input guarantee uses the approach theorem.

Separate native replays expose 143 literal messages at ticks 1430–1572
and test a shortened receiver with a substitute gap. In the latter test,
clearing the high at tick 1535 reverses the contact at tick 5440 and
suppresses the positive report at tick 19630. Lean covers the full clocks,
all input widths and all ordinary ticks.
