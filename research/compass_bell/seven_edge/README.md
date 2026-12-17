# Repeated vetoes and arbitrarily late stationary reports

A fixed 67-cell disturbance crosses one 15-cell period in 70 ticks.
The receiver tests **01 at sites 0 and 1 on every tick**. It also
has an exact interpretation as a second fixed 3,384-phase cyclic tag
program. This time both sides have a certified infinite silent run
and arbitrarily late positive runs.

## Installation

On the untouched background, repeat `011110111010110` starting at
site 1 in both directions. Equivalently, read `011010111011110`
from site 0 going left. Any finite string may overwrite the interval
starting at site 2. The remaining background holds its absolute phase.

The untouched background issues a vetoed request every seven ticks
forever. Changing just site 3 produces a first report at tick 7.
For a family with no upper time limit, choose n ≥ 1 and replace
sites 15n+1 through 15n+67 by the 67 bits of `0x320436a0077c657c1`,
least significant bit first. Leave everything else alone.

* The requests are at ticks 6, 13, 20, …, 70n−1.
* Exactly the first 10n−1 requests are vetoed.
* The first report is at tick 70n.
* The claims remain true if every cell farther to the right changes.

Only the position of the patch depends on n. Its size stays at 67
cells. The delay comes from the distance to the detector, and the
formal cyclic tag input includes that distance. The family gives
unbounded latency with a fixed background and a fixed disturbance.
It does not show unbounded latency with both patch size and position
bounded.

## What the receiver reads

Until the first report, site 0 follows `0111111` periodically. At
tick 7j+6, a zero at site 1 requests a report and a one at site 2
vetoes it. The next site 1 is the NOR of those two bits and the next
site 0 is zero. All earlier detector checks are included in the proof.
Flipping just the veto bit in a separate diagnostic copy reverses
the next tick's decision at every request. No edits are used during
a normal run.

A finite prefix certificate proves the 70-tick crossing with an
arbitrary upper suffix. Each step tries both values of the cell just
beyond the known prefix. The checker can discard the high bit if its
list of cases grows past 15. At the return it retains the same 67-bit
prefix. Shifting by one spatial period preserves the quiet part of the
orbit, so the same crossing proof applies again. A light-cone argument
transfers the result from finite integers to arbitrary rows.

## Cyclic tag source

This variant keeps the [binary scanner](../seven_source/README.md),
including its clock, alphabet, token lengths and marked phase 4. Two
changes to the terminal pass are fixed in the appendant table.

1. A single marker follows the first positive site. At time 6 modulo
   seven it emits eight flags precisely when sites 1 and 2 are zero.
2. The end token emits 16 new digits containing the next phase of
   the periodic tail. The data origin moves one position per tick,
   so the represented right boundary advances a full period.

For every finite replacement w, the tape `Edge.tape w` reaches its
marked one exactly when the receiver fires on `Edge.stripe.row w`.
At each preceding tick a generated frame agrees with the entire
positive physical line, including the known periodic tail. On the
untouched input the tape grows past every bound and is never exhausted. Both the first physical
report and the first marked cyclic tag bit can exceed any prescribed
bound. These are two implementations of one particular recurrence.
There is no claim of general cyclic tag simulation, undecidability,
or a fixed ratio between binary pops and physical ticks.

## Replay

```sh
python3 -m research compass_bell_aperture_seven_edge 1000
python3 -m research compass_bell_aperture_seven_edge 20 --silent
python3 -m research compass_bell_aperture_seven_edge 20 --edit 50
python3 -m research compass_bell_aperture_seven_edge --source 10
python3 -m research compass_bell_aperture_seven_edge --source ''
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_edge.py'
```

The first replay checks 10,000 requests, 9,999 vetoes and the first
01 at tick 70,000. The diagnostic brings the first report on the
20-period row forward from tick 1400 to tick 357. The two NumPy
source replays each run 24,363 scans, including the final partial
scan when marked. Data `10` changes site 3 and reaches the marked
one after 238,787,442,364 pops. Empty data has no mark in the sampled
seven updates. The Lean proof covers the full infinite run.

## Lean

Import `Rule30.CompassBellApertureSevenChallenge` in namespace
`Rule30.Watched.Control.Seven.Edge`. See `alarm_iff`, `synchronized`,
`endless`, `enlarges`, `oneBit` and `arbitrarilyLate` for the source correspondence
and both outcomes. Theorems `interior`, `exterior`, `arrives` and
`intervene` give the fixed patch, requests, vetoes and diagnostic.
The suffix-independent versions are `persistent` and `ongoing`.
