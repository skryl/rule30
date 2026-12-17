# One stationary halt word for arbitrary two-counter tables

[Path.simulation](../../../Rule30/TwoColumnMachine.lean) proves the repository's
`Two.Realizes` contract for every finite instruction table. A single
eleven-site detector watches sites −10 through 0 on every Rule 30 tick.
It fires once iff the source halts. Each initial site is computable.
Each row has an alternating left tail and a blank right tail. The
missing part of a universality proof is a uniform algorithm producing
the finite middle. [Path.reduce](../../../Rule30/TwoColumnSeam.lean) shows why
even finding a left boundary here would resolve the source halting
problem.

[All two-label machines](../column_twin/README.md) admit an explicit
sharp cutoff and a linear-width finite input for this construction.
[All three-label machines](../column_route/README.md) have a sharp cutoff
and quadratic width. [Four labels](../column_height/README.md) also
have an effective finite input, with a sufficient cutoff of 40B.
[Five](../column_blind/README.md) and [six](../column_transfer/README.md)
labels admit quadratic cutoffs. The [specialized layout](../column_sheet/README.md)
can fix individual instructions and leave others free.

## What goes into the row

Fix M labels, an initial label q and a declared capacity B with
`0 ≤ X,Y < B`. The default B is the smallest power of two greater
than both operands, with minimum 2. It bounds the *initial* pair
only. The [schedule](../../../Rule30/TwoColumnSchedule.lean) depends just on
M, q and B.

* Stage h enumerates [candidate first halts](../../../Rule30/TwoColumnPath.lean)
  at source depth h, starting with h = 0. Keep paths consistent with
  some table and some pair in the declared square. X and Y feasibility
  are separate interval tests.
* Give each surviving path a [thirteen-tick trial](../column/README.md).
  Site zero carries `0 1 A 1 X′ 1 Y′ 1 D 1 0 0 1`. A checks all
  instructions used on the path, X′ and Y′ test the respective
  initial operands against its bounds, and D checks the final HALT.
  [Path.pins](../../../Rule30/TwoColumnCost.lean) recovers all four signals on
  the actual orbit. Finish each stage with thirteen high ticks,
  including when there are no candidates.
* Synthesize that column by left permutivity. The first j+1 bits
  suffice to compute the initial cell at −j. Positive sites start
  blank. Temporal signals are separate, but a spatial input cell can
  depend on several signals. This is inverse synthesis of path tests,
  with no claim of a local readout of both current registers.

The word `11101010101` occurs at offset 1 exactly on a successful
trial. [Path.stage and Path.unique](../../../Rule30/TwoColumnHit.lean) locate
the only possible hit in the interval from `tick h` inclusive to
`tick (h+1)` exclusive, for h the first halt depth. The relation
records source states and orbit rows at stage starts. Each continuing
step takes strictly positive time with silence throughout. All
timing and detection use the same orbit without external writes.

## How much time and space

There are `P = (2M² + 2M + 1)^M` possible tables. Each trial has a
witness table and initial pair. Distinct paths, even across stages,
cannot share the same witness. [Path.cost](../../../Rule30/TwoColumnCost.lean)
bounds the end of stage h by

    13 (h + 1 + min(B² P, P (h+1)(h+2)/2)) ticks.

This bounds physical time, excluding the cost of computing the input.
There are finitely many active trials, with no known final index from
this count. [Path.same_width](../../../Rule30/TwoColumnFinite.lean) proves that
a common k exists for all tables and initial pairs with these dimensions.
The first k trials give 13k temporal bits and a finite patch of 52k+1
sites. Installing that patch reproduces the exact entire row.

## Where the encoder problem enters

[Path.occupied and Path.cut](../../../Rule30/TwoColumnLimit.lean) show that
truncating at stage k gives the correct row **iff** every first halt
in this class occurs before k. Even a program with immediate HALT
still has a low first tick for every occupied stage.

Changing the period or phase of the left exterior cannot hide this
information. If a periodic description of even one row starts its
middle at S, its left tail must alternate up to S by periodicity.
For `n = floor(max(0,−S)/2) + 1`, the pinned one at −2n forces the
origin high forever by tick 9n. Every stage from n on starts later
than that. Thus all first halts occur before n. [Path.seam and
Path.reduce](../../../Rule30/TwoColumnSeam.lean) turn this into a bounded
decision procedure for every table and initial pair in the class.
This argument applies to these rows. It does not rule out other
encoders or establish universality.

## Reproduce

```sh
lake build Rule30.TwoColumnCost
python3 -m unittest discover -s tests -p test_two_column_machine.py
python3 -m research two_column_machine 1 6 --size 8
python3 -m research two_column_machine 5 6 --size 8
python3 -m research two_column_machine 5 8 --size 8
```

The driver decrements X until it takes the zero exit to HALT.
Both six-stage prefixes take 273 ticks. The first reports at tick
118. The second stays silent until tick 274 in the longer replay.
The finite driver pads its requested prefix with ones. For arbitrary
tables this tests that prefix only. Use `cell` for individual sites
of the untruncated input. Tests compare all 169 two-label tables at
both entry labels and all four binary operand pairs. The repository
crosscheck compares every column tick of two schedules to Lean.
