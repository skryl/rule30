# Finitely many enabled gates on the common clock

`Rule30.Two.Reach.First.Resident` modifies the [first-HALT verifier](TWO_REACH_FIRST.md).
For every ordinary two-counter table and input, one Rule 30 row handles
all horizons. Every initial cell is computable. Each row agrees with
the same 12,238-periodic background sufficiently far to the left and
is blank to the right of site 7.

**The finite width is existential.** For this construction a computable
upper bound on that width would decide two-counter halting. The
infinite-run observation is a moving packet. The stationary all-tick
detector applies to a chosen finite deadline.

## Input and clock

Write `M=m+1` for the number of labels and `P=(2M²+2M+1)^M` for the
number of tables. Each possible first stop in the common schedule has
a slot. A slot is enabled by the dimension, entry label and two
independent interval tests on the initial registers. The intervals
come from the hypothesized path, before seeing the table. An enabled
slot runs the original table and threshold checks, including the
terminal HALT flag. No tested program is executed by the generator.

A slot with `L` pins gets `2·((2L) mod 5)` extra high commands.
Each high pair cancels. The duration is a multiple of five, so
replacing the entire slot by low commands also gives the identity.
Five low commands close each stage. Timing is independent of program,
entry and operands.

For fixed entry and operands, every enabled candidate realizes a
first stop of at least one possible table. A deterministic table has
only one such path over all horizons. Thus **at most P slots can ever
be enabled**. Enumerating tables is used only in the counting proof.
The physical launch bit of every gate is given by `raw`.

* `sample` and `bounded` give the exact negated answer on packet bit 5.
  Through source step `h`, with common release `D=Global.release m h`,
  `resources` bounds the time by `195·(D²+2D)`.
* `finite_patch` gives an ordinary `Encoding` with the same finite seam
  for all tables at fixed entry and operands. After the last high,
  only rotations remain. If the first `n` commands contain all highs,
  then outside a left radius of `939+633n` the row agrees with
  `Dwell.profile`. This follows from the synchronization proof in
  `TwoFeedbackFiveDwell`, including its exact periodic phase.
* `fixed_ray` and `finite_limit` prove that the bit at tick `195k` and
  site `5−90k` settles to zero on halting and one on nonhalting.
  The settling index can also be chosen uniformly over the P tables.
  Intermediate samples within an unfinished slot may fluctuate.
* `pulse` separately gives a finite board for any deadline. The fixed
  detector fires exactly at its designated tick if the answer is yes.

## Why a geometric bound would decide halting

A dense tape can mix earlier commands into later cells. Merely
bounding the last possible command and bounding the actual geometric
radius are different issues. `certificate` links them. Suppose an
exterior radius `r` is known, and commands `[n,k)` are all low with

```
57k ≥ max(r,939+633n).
```

The true row and the row that follows its first `n` commands by lows
agree on the near field by the dense prefix theorem. The two radii
give equality on the rest of the left tail. Equal physical rows have
identical launch bits for every future command. Thus the true stream
is low forever after `n`.

Starting at stage `floor(r/57)`, advance from stage `a` to
`17+12·count(a)`, where `count(a)` is the cumulative command count.
Among P+1 consecutive intervals of this kind one must contain no
possible accepting stage. That gap meets the certificate inequalities.
After P advances the start of the gap has been reached or passed.
`cutoff`, `check_iff` and `patch_check` make this a finite Boolean test
for the full halting question given a correct radius. They do not
supply a radius or assume an oracle in the row generator.

## Verification

```sh
lake build Rule30.TwoReachDwellBound Rule30.TwoReachDwellCount
python3 -m unittest discover -s tests -p test_two_reach_dwell.py
```

The Python tests compare the enabled slots with first stops over all
169 two-label tables on small inputs, check all five packet states,
and replay physical gates with one changed operand or changed program.
They compare the finite continuation by lows with the dense compiler,
including a full background period and straight-ray samples.
`two_reach_dwell.cell` computes one cell of the infinite-run row.
`patch(word)` only installs a *given* finite prefix followed by lows.
