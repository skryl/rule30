# A chronological reader for Bell and an advancing pair

The Lean results here live in `Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan`.

For every marked cyclic tag table and binary input, a finite patch
between the blank and 143-cell tails gives an exact halt report to an
external reader. At the end of a successful test one actual Rule 30
cell is high. On an unmarked computation every test stays silent,
including any steps after the original source runs out of tape.
[The proof](../../../Rule30/CompassBellCrest.lean) composes the reader with
[Drain](../../general/drain/README.md), which turns a source mark into a final singleton one.

The reader receives **no source execution, launch schedule, or time
until the next command**. It processes the ordinary moving rows in
order. The alarm checks a fixed record and the history of two adjacent
sites, with both sites stationary throughout one test. A later test
can use a different pair and a longer history.

**The address control is still external.** The reader stores a head
address, a next-write address and up to one snapshot of six raw bits
per observed digit plus a fixed header phase. Its addressing range,
snapshot size and the silence length in the pair test are unbounded.
The selected pair can have the same history as an unrelated pair.
A fixed local Rule 30 halt signal remains open.

## Two compact starts

Take the three appendants `1`, empty and `10`, with phase 1 marked.
The compact starts use a fixed table, a fixed finite master record
and one cell at installation to distinguish `1` from `10`. They skip
the general Drain translation.

| Event | Input `1` | Input `10` |
| --- | ---: | ---: |
| First command | 5,120 | 550,912 |
| First pop complete | 117,760 | 589,824 |
| First pulse through the original rear | 13,312 | 851,968 |
| First pulse through the second digit | 1,690,624 | 851,968 |
| First alarm on the chosen pair | 1,690,637 | Never |

On `1`, the first command writes the one consumed by the marked
second command. The chosen pair at sites 1,690,596 and 1,690,597
shows `00` for 13 ticks, then the right cell goes high. The alarm
is at the latter tick. On `10`, the live tapes repeat
`10 → 01 → 1 → 10`. Every visit to phase 1 consumes a zero.
The first append moves the selected rear past the second digit.

[Example.common](../../../Rule30/CompassBellCrestExample.lean) proves that the
**entire moving rows coincide** at the two first pulses through the
second digit. The same physical test at that digit would accept the
silent input at 851,968 plus its transit time. The approved address
distinguishes the two. These two compact starts have the same freely
translated spatial and temporal words by `Example.sameWords`.
The general installation uses separate permanent records.

## Recognizing a command without a countdown

In moving coordinates ray i at tick t is physical site i+t. The
initialization recovers the table and input from [Port](../port/README.md)
using the finite patch size. Write B for a fixed scale, j for the
head index and n for the first free digit. The proof uses time units
U(a) = 32 × 64ᵃ measured from the preparation seed. In the running
receiver the observations are cell comparisons.

* A [snapshot](../../../Rule30/CompassBellCrestPhoto.lean) at address a holds
  the phase of the 416-tick header and the values at the first 6a
  carry taps. Two snapshots match exactly when their ages agree
  modulo 13U(a). A test against 13 calibrated snapshots recognizes
  the multiples of U(a).
* The first command compares against a pattern computed from the
  installed input. Each later pop finishes at the first positive
  clearance at address B+j+1. The actual bit on ray 11 at the opening
  chooses the appendant.
* When the pop leaves a survivor, capture one snapshot at the old rear
  B+n−1 at clearance. Wait a bounded number of returns to that snapshot.
  For an empty appendant the count is zero. When the pop empties the
  tape, count additional clearances at the new head instead.

The [return count](../../../Rule30/CompassBellCrestTurns.lean) uses only the
appendant and the end phase. Both counts are below 64^(W+1), for
table width W. The [reader](../../../Rule30/CompassBellCrestReader.lean) never
reconstructs the surviving word. [Ready.delivers](../../../Rule30/CompassBellCrestChronology.lean)
identifies its messages with the earlier execution-based specification,
including every zero between openings.

## The pair test

A nonempty opening has rear r = B+n−1 and lies in the interval
(13U(r)/2, 13U(r)]. Only a marked singleton one reaches the right
endpoint. Each emitted bit increases the rear by one. The initial
row is prepared at half the first endpoint.

Use the next-write address with a fixed delay from ray 11 to the
record edge. The selected post is the last carry tap in that rear's
snapshot. Test the record and every intervening zero through the post.
The test detects multiples of 13U(r). The [window proof](../../../Rule30/CompassBellCrestPulse.lean)
covers the delay in the old address, the entire write at the new
address and all intermediate rows. This version uses no separate
balance of credits, record-level counter or labelling of live pulses.

The same zero test has a [physical pair form](../../../Rule30/CompassBellCrestPair.lean).
Let s be the record's left edge and d the distance to the selected post.
For a departure at tick t the right site is s+t−⌊d/2⌋. Both sites must
be zero for ⌊d/2⌋ ticks. Then the right site must be one, and for odd
d it must stay one for one more tick. The elapsed time to the final
reading is ⌈d/2⌉. Across tests the final times strictly increase and
the sites can move by at most the elapsed number of ticks. The
[clock](../../../Rule30/CompassBellCrestClock.lean) makes all skipped ticks
silent. These tests may overlap and the fixed record is still checked
at departure.

## Checks

~~~sh
lake build Rule30.CompassBellCrestExample
make orbit_fast
python3 -m research compass_bell_crest --verify
python3 -m research compass_bell_crest --extended
python3 -m unittest discover -s tests -p test_compass_bell_crest.py
~~~

The [finite replay](compass_bell_crest.py) evolves 64 moving rays
and the intact 143-cell periodically repeating tail. The native
verification independently installed 26,810 and 1,704,122 patch
cells, evolved both full light cones and matched all 64 observed
cells on each of 1,690,670 and 852,020 rows respectively. The pair
test was compared with the blank interval and the westbound 01
test on each matching record. The extended run uses the periodic
strip alone. It checks 42 returns to the saved snapshot on `10`.
The infinite silence guarantee and the general source correspondence
come from Lean.
