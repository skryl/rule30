# A majority gate with one input cell per vote

For any number `n` of inputs, choose a nonnegative threshold `k`.
A single Rule 30 run answers whether at least `k` input cells were
initially high. Use the same detector at every size and every threshold.

* Observe site −12 at time `t` and site 0 at time `t+12`.
* A high followed by a low is a report. Any report means yes.
* On a no instance the detector stays silent forever. On a yes instance
  a report completes within the public time bound below.

This is a fixed local spacetime event. It gives a single threshold gate.
To compose gates in a larger circuit we still need an internal handoff
that uses the report as an operand. The gate alone does not establish
all of TC⁰ or Turing universality.

## Try it

From the repository root run the following commands.

```sh
make orbit_fast hidden_tile_pin
python -m research.general.grid_revisit.grid_revisit_majority 101
python -m research.general.grid_revisit.grid_revisit_majority 100
python -m research.general.grid_revisit.grid_revisit_majority 100 --at-least 1
python -m research.general.grid_revisit.grid_revisit_majority 000 --zero
python -m unittest discover -s tests/python/general -p test_grid_revisit_majority.py
```

The first two examples use the same three-vote majority gate, `k=2`.
Both runs watch through tick 56,884. Input `101` reports first at
tick 56,349 and `100` never reports. Only the initial bit at site
10,308 differs. The runner passes the row and deadline to the detector.
It does not supply the population or the expected output.

## Loading

For 0-based input position `j<n`, set the cell at

```
832 + 9476 (n − j)
```

to the literal input bit. All other initial cells depend only on `n,k`.
The default chooses strict majority, `k=⌊n/2⌋+1`, so ties give no report.
The all-zero variant loads one complemented bit per vote and uses `k=n`.
It accepts the empty input, whereas strict majority rejects it.

The background is the even-high checkerboard for sites below −4T
and blank for sites above `1803+9476n`, where

```
L = 1 + 9n + max(n+1−k, 0)
T = 4 + 1896 L  ≤  3796 + 18960 n.
```

The finite patch spans at most `16988+85316n` cells. These are linear
bounds on the initial support and the elapsed number of Rule 30 ticks.
Constructing the fixed western patch via inverse evolution and simulating
a whole spacetime cone each have their own costs.

## Why it works

1. The selector builds a pulse train. Each input contributes 504 pulses
   if high or 560 if low. The shared header and trailer supply another
   56. At tick 4 the Echo counter receives `56m` pulses, where
   `m=1+9n+number of zeroes`. A pulse is the twelve-symbol history
   `200212201220` of the effective neighboring pair on a moving ray.
   The stage layout can be prepared entirely on an all-zero word.
   Loading then just writes the stated pins.
2. Echo uses 56 pulses in 1896 ticks and advances 1896 rays. These
   cancel in ordinary space, so every comparison uses the same sites.
   While the count lasts, the values at the two observations agree.
   Exhaustion produces a 25-cell word guaranteeing a high then a low
   at `t=4+1896m+1440` and `t+12`. There may be earlier reports.
3. The algebraic comparison `m<L` is exactly “at least `k` ones.”
   In this case the guaranteed event completes by `T`. The western
   patch cannot affect those cells before that deadline.
4. If `m≥L`, the incoming clock remains unchanged long enough for the
   same patch to restore a checkerboard through site 0 by `T`. Site 0
   stays high forever. The low half of a late report is impossible.
   No future behavior of the spent train needs interpretation.

## Lean statements

The [pulse generator](../../../Rule30/SelectorWeightedMeasureOrbit.lean)
and [physical loading proof](../../../Rule30/SelectorWeightedMeasurePins.lean)
supply the source. The detector proofs are in
[`Signal`](../../../Rule30/GridRevisitMajoritySignal.lean),
[`Timing`](../../../Rule30/GridRevisitMajorityTiming.lean) and
[`Cap`](../../../Rule30/GridRevisitMajorityCap.lean).

Under `Rule30.Grid.Revisit.Majority`,
[`Core`](../../../Rule30/GridRevisitMajorityCore.lean) provides
`threshold`, `strict`, `none`, `signal`, `rejection`, `west`, `east` and
`size`. [`Pins`](../../../Rule30/GridRevisitMajorityPins.lean) provides
`raw`, `positions`, `common`, `single` and the deadline equivalence
`observed`. The [Python replay](grid_revisit_majority.py) independently
prepares the common template, loads literal sites, and scans the orbit.
