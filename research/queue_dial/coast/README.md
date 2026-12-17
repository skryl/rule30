# One continuous one-cell trajectory through Penta

[Coast](../../../Rule30/QueueDialCoastResult.lean) follows all the binary
commands of a Penta run with **one probe reading one cell at a time**.
The probe starts at site −1. On each ordinary tick it either moves
one site east or stays where it is. A failed comparison triggers
a one-tick pause. Once a pair differs, the probe retains that ray
through the rest of the command and into the next one.

No new probe is launched at later commands. This removes the resets
of [Skate](../skate/README.md). Probe motion, timing and report
selection are still external. The reader has two unbounded width
gauges, a sweep clock and a separate report calendar. The probe
steers using its own readings. Its absolute time carries the queue
encoding up to a known shift. This remains an observer result.
There is no fixed local halting alarm or universality claim.

## How one command works

Use the [Gauge](../gauge/README.md) front and rear widths H and P.
Spend an extra H² ticks in initial setup. Always move east by one
cell per tick except for the explicit pauses below.

1. At the front of each command reserve 63H² ticks for searching.
   Use up to 4H rounds of eight front laps each.
2. In each round sample the cell under the probe after four laps
   and again after six laps.
3. If the readings agree, pause on the last tick of that round.
   This moves the probe one ray west relative to the moving origin.
   Start the next round.
4. At the first unequal pair, stop searching. The head is high if
   the earlier bit equals the current reference bit. Continue east
   through the unused search budget.
5. Spend eight more front laps for a high or ten for a low. Perform
   the usual gauge updates, selected writes and program rotation.

The reference uses just 143 phases. Start at phase 77, decrement
modulo 143 on each pause and otherwise leave the phase alone.
Compare with the corresponding Flare bit.

## Why the first unequal pair exists

Write T for the rightmost change of the tick-one row after 2H ticks
in moving coordinates. At **every** round the two samples are
separated by exactly 2H ticks. The [moving front invariant](../../../Rule30/QueueDialCoastRay.lean)
gives the same rightmost difference T for every such interval.
A pair east of T therefore agrees, and a pair at T always differs.

The first search starts east of T. The next command's rightmost
change lies strictly west of this one's, so the retained ray is a
valid starting point indefinitely. The bound from
[Skate](../../../Rule30/QueueDialSkateRange.lean) puts T at or east of −4H.
Fewer than 4H pauses suffice. All pairs fit inside the reserved
interval, since the full search costs at most 32H² ticks.

## Why the bit is authentic

For a live queue b followed by v, the age since tick one at entry is

```
H (6 + 2b + 8 body(v)) + H².
```

At the first sample of round k, dividing the age by 2H gives

```
5 + b + 4 body(v) + H/2 + 4k.
```

The H/2 term is even. At T the bit flips every 2H ticks, so the
first sample matches the reference exactly when b is high.
[Signal](../../../Rule30/QueueDialCoastSignal.lean) proves this for every
round. The next front width is 8H. Its new age shift is 64H², which
explains the fixed 63H² budget and keeps all later reads aligned.

[Path](../../../Rule30/QueueDialCoastPath.lean) verifies the observer's
successive commands using the comparison rule. [Track](../../../Rule30/QueueDialCoastTrack.lean)
constructs the corresponding trajectory on every ordinary tick.
That witness uses the mathematical release dates to identify its
segments. The online reader obtains its actions from the comparisons
and the gauge sweeps. [Probe](../../../Rule30/QueueDialCoastProbe.lean)
shows that every attempted reading occurs on this one trajectory.

This applies both to Gauge's fully generated raw Penta families
and to all compiled two-counter inputs. For the latter, a designated
high occurs exactly on termination. Terminating runs eventually give
highs on every report. Any cofinal selection of reports suffices
while the probe continues to follow the intermediate commands.

## Checks

A [diagnostic flip](../../../Rule30/QueueDialCoastVeto.lean) at T on the
command-entry row leaves all earlier pairs unchanged. It complements
both samples of the selected pair. The search makes exactly the same
pauses and reaches the same site, yet its answer reverses.
Ordinary evolution uses no flips.

```sh
lake build Rule30.QueueDialCoastResult
python3 -m research queue_dial_coast
python3 -m unittest discover -s tests -p test_queue_dial_coast.py
```

The replay checks every queried cell against the native runner.
On the small one-appendant table `1` with input `1`, the first two
searches begin at ticks 385 and 17,409. Three pauses and then eight
more reach offsets −4 and −12. Both decisions are high. Replacing
the appendant by `0` gives a generated low on the second search.
