# A fixed alarm distinguishes two stored inputs from their collision

At every tick check for **1100110** starting at any of the five fixed
sites 0, 2, 4, 6 and 8. This reads a span of fifteen cells on the
current row. It requires no clock or history.

Two separately installed bits can each remain hidden forever. Put
them together and they generate a half-adder and a signal that reaches
the detector from any distance `s ≥ 53`. The unedited run reports
exactly on input 11.

## The four runs

Start with the zero tile of the [period-17 field](../overview/README.md)
at phase one. A block starts at `s−25` and repeats every 26 sites to
the left and right. Equivalently site i contains bit `(i−s+25) mod 26`
of the first phase, counting from the low end. For input A flip s
when A is one. Independently flip `s+6, s+8, s+10` when B is one.
The initial cells at s and `s+6` are A and B.

The next three readings are the results of ordinary Rule 30.
The right column is the first hit observed in the replay for s = 53.

| A B | Tick 8 at s+8 | Tick 12 at s+8 | Tick 13 at s+12 | First hit |
|---|---|---|---|---|
| 0 0 | 0 | 0 | 1 | Never |
| 0 1 | 1 | 0 | 1 | Never |
| 1 0 | 1 | 0 | 1 | Never |
| 1 1 | 0 | 1 | 0 | 359 |

[The detector theorem](../../../Rule30/HiddenBeaconGate.lean) in namespace
`Rule30.HiddenBeacon` proves the detector equivalence for all distances.
[Arithmetic](../../../Rule30/HiddenBeaconArithmetic.lean) verifies the
physical XOR, AND and NAND on all four inputs.

## What causes the report?

Flip the XOR once at tick 8, site `s+8`. Let the row resume evolving.
For B = 0 this changes the later carry. For B = 1 this changes the
later NAND. In **all four** edited runs there is a report, including
the original positive case. A fault can therefore mimic a true result.
The proof of the AND test applies to the four specified installations.
The intervention shows a causal effect. It gives no evidence that the
alarm depends exclusively on the carry.

The [edit proof](../../../Rule30/HiddenBeaconEffect.lean) checks a
27-cell region of the edited row. Outside that region the initial
four sites are outside the backward light cone. In all four cases
the residual disturbance produces the same type of travelling front.

A different experiment tests how long the choice can be retained.
Start with A = 0. Leave the cell for B alone and wait `17n` ticks
for **any** n. The entire row has translated east by `17n`. Flip
one cell at `s+17n`. The fixed detector now reports exactly when B
was one. At s = 53 and n = 10 the first positive report is at
tick 1685. [The delayed test](../../../Rule30/HiddenBeaconWait.lean)
proves the result for every n, including zero. This experiment
requires a diagnostic change. Finding a computation that generates
an equivalent trigger at its own stopping time remains open.

## An alarm for any launch time

The same detector has an independent guarantee on a uniform field.
Take any temporal phase p modulo 17 and position k modulo 26.

* An isolated flip at s remains silent in exactly four of the
  442 alignments. They are `(1,25), (2,25), (14,9), (15,9)`.
  In each case the altered bit belongs to a different legal recurring
  record. Both [storage layouts](../../../Rule30/HiddenBeaconStore.lean)
  allow independent labels on every block, including infinitely many
  labels. No arrangement within either layout ever contains the alarm
  word. The [classification](../../../Rule30/HiddenBeaconExact.lean)
  distinguishes these four settings on the uniform background.
* Flips at **s and s+2** cause a report for **every** alignment.
  This covers a fixed s at any starting time on the uniform orbit.
  In [Timing](../../../Rule30/HiddenBeaconTiming.lean) the detector
  stays in place. Only the proof uses the time and phase.
* All positive launch guarantees tolerate arbitrary cells at and
  beyond `s+366` on the launch row. Silence in the four exceptional
  cases requires the stated continuation.

If u is the delay after a successful launch, some report satisfies

~~~text
68s − 1770 ≤ 10u ≤ 68s + 3418.
~~~

This bounds the time to receive a signal. It need not be the first hit.
No detector uses this inequality.

## Checking the infinite part

The [launch verifier](../../../Rule30/HiddenBeaconLaunch.lean) follows
a finite strip, discarding two eastern bits on every tick and checking
its western pair against the clock. The [table](../../../Rule30/HiddenBeaconTable.lean)
gives a strip location, duration and travelling prefix for each case.
The [kernel checks](../../../Rule30/HiddenBeaconCheck.lean) verify those
hints from Rule 30. The [travel theorem](../../../Rule30/HiddenTileWire.lean)
then advances the front ten ordinary sites west every 68 ticks.

If the front starts at j, the word appears at `j+6` four ticks later
and at `j−7` after fifty ticks. On subsequent passes subtract ten
sites from both positions. One sequence has even positions and
therefore passes a tested start. The [word proof](../../../Rule30/HiddenBeaconWord.lean)
derives the spatial comparisons and the delay bounds for this part.

## Reproduce

~~~sh
python3 -m research.hidden_tile.beacon.hidden_tile_beacon --placements
python3 -m research.hidden_tile.beacon.hidden_tile_beacon --site 106 --wait 24
python3 -m research.hidden_tile.beacon.certificate | cmp - Rule30/HiddenBeaconTable.lean
python3 -m unittest tests.python.hidden_tile.test_hidden_tile_beacon
lake build Rule30.HiddenBeaconWait
~~~

The tests include a scalar implementation based on Rule 30’s local
truth table, all 884 placements and a fresh certificate search.
Only the Lean results establish all-time silence.
