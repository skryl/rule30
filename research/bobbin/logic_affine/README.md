# Limits on retained unary registers in the five-rule FIFO

At a register boundary, the count `n` may occupy any number of runs
`w^n`, interspersed with constant words. All digits are positions of high
commands modulo five in the original Bobbin source. The sum of the lengths
of the run words lies in `[1,B]`. The sum of the lengths of the constant
words is at most `B`. The layout and the write cursor can change at every
step and for every input. The same `B` applies throughout.

Assume every positive count is available initially. Each requested step
must work on every live representation of its input. At step `j` the
implementation can take any number of complete FIFO sweeps up to
`cost(j)`. This allowance may grow arbitrarily quickly with `j`, but
must be uniform in the count. A sweep processes all the highs present
at its start, leaving their descendants.

## Consequences

* No such implementation performs repeated `n+1 → n` for all positive
  `n`. It already fails on some input in the first `B+1` steps.
* Repeated exact `d*n → n` with positive `d` requires a power of five.
  Any other denominator fails on some input within `B` steps.
* Write `H` for the total allowance through `k` divisions. Then
  `d^k ≤ B · 5^(H−⌊H/3⌋)`. In particular, if `B ≤ 5^b` and
  `d = 5^u`, then `3uk ≤ 2H+3b+2`. Dividing by five requires at least
  three sweeps per two divisions in the long run.

These are necessary conditions. The [quotient example](../logic_quotient/)
uses growing control words as the requested number of divisions increases.
The bounds leave open input-dependent sweep allowances, changes of layout
with unbounded overhead, nonlinear encodings and checkpoints inside sweeps.
They do not exclude universality of the original system.

## Why three phases cost only two powers of five

Let the jump of a word be its count of digit 3 modulo five and its mass
be the number of highs it will write modulo five. Five copies of any word
restore the entering cursor. Their children have mass zero. To see this,
a word of jump zero repeats the same output five times. Otherwise the
five copies visit all five cursor offsets. Each written position ranges
through every digit once, and the five masses sum to five. In the same
calculation the children's jump is zero for a parent of mass zero.

Take twenty-five copies as five batches of five. Each batch ends at the
initial cursor and produces the same output word of mass zero. Five copies
of that output restore the second cursor and leave a word of jump zero.
The third cursor is therefore restored too. Five copies alone can fail
already at depth two, as witnessed by the block `34` entering at `00`.

Repeat this argument down the tree of phase histories. For
`r = H−⌊H/3⌋`, a run of `5^r` identical words preserves every history
of length at most `H`. Consequently, a layout at count `5^r t` follows
the same actual sweep cursors as the same layout at zero. At any fixed
depth up to `H`, its output length is exactly `X t+Y`, where `X` and
`Y` are nonnegative and `Y ≤ 2^H B`. The zero-count layout here is a
comparison word. No hypothesis that it is a live register is required.

For a single transfer from `5^r d t` to `e t−b`, take
`t > 2^H B+B b`. Let the output layout have rate `A` and constant length
`C`. Comparing lengths gives

    X d t + (Y + A b) = A e t + C.

The remainders on both sides are below `t`. Thus `A b ≤ B` and `d`
divides `A e`. No common choice of input layout, duration or output
layout over a family of inputs is needed. Taking `b=B+1` rules out
that many decrements. For `k` exact divisions use the accumulated
denominator `d^k` and `e=5^r`. Any factor larger than one coprime to
five would force its `B`th power to divide `A ≤ B`.

## Reproduction

The Lean entry point is `Rule30.BobbinLogicAffineRate`. In the namespace
`Rule30.ForwardLoom.Bobbin.Fifo.Affine`, `hidden` gives the phase bound,
`affine` the actual sweep lengths, and `rigid` the single-transfer test.
The register results are `onlyFive`, `noDecrement`, `slope`, `rate` and
`noSingle`.

    python -m research.bobbin.logic_affine.bobbin_logic_affine
    python -m unittest tests.python.bobbin.test_bobbin_logic_affine

The example starts at cursor 4 with `14 (43)^n 3 (214)^n 0`. For
`n=25t` the three entering cursors are `400`, the final cursor is 0
and the output length is `125t+4`. The checks also try all 3,125
combinations of two-digit words and three entering cursors.
