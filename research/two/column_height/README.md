# How much can one counter grow before a first halt?

[The four-label installation](../../../Rule30/TwoColumnHeightInput.lean)
gives every four-label two-counter machine and every pair of initial
operands an effective finite row. It uses the same fixed eleven-site
halt detector as [the general construction](../column_machine/README.md).
The detector fires once iff the source halts, with silence at all
intermediate ticks. This extends [the three-label result](../column_route/README.md).
There is no claim of universality for this decidable class.

The proof uses two bounds that hold for **any number of labels**.
Write M for the number of labels, B for a positive bound strictly
above both initial registers, and h for the first halt depth.

## Heights on an arbitrary first-halt path

[Height.falls](../../../Rule30/TwoColumnHeight.lean) examines two visits to
the same label with the same Y. If X stays positive from the first
visit until just before the second, it must be smaller on return.
Otherwise the segment repeats with a nonnegative X displacement.
Any number of repetitions would have the same control path, so
the actual halt label would already have occurred earlier.

Consider an interval in which X finishes above a level F at least as
large as its starting X. Above F, suppose Y is restricted to a band
of N consecutive integers. Take the **last** visit to each level
between F+1 and the ending X, inclusive. X can rise by only one at
a time. These visits occur in increasing order and X stays positive
between them. Each has a distinct pair (label,Y), so the excess
above F is at most MN. [Height.limit](../../../Rule30/TwoColumnHeightLimit.lean)
proves this bound without requiring monotonicity of either register.

### If one register never increases

When Y is nonincreasing, any two times i ≤ j satisfy

    Xⱼ − Xᵢ ≤ M(Yᵢ − Yⱼ + 1).

Consequently the value C = X + (2M+1)Y strictly falls between
different Y levels. At equal Y the label and C together determine
the whole state. A first-halt path never repeats a state, and C
never exceeds its initial value by more than M.
[Height.clock](../../../Rule30/TwoColumnHeightClock.lean) therefore gives

    h < M (X₀ + (2M+1)Y₀ + M + 1) ≤ M (2M+2) B.

A register that is never tested can instead be discarded. Replace
its increments by unconditional jumps implemented as a test with
equal exits. [The projection](../../../Rule30/TwoColumnHeightProject.lean)
preserves the program counter and the other register at every step.
Exchanging X and Y gives the same uniform bound.

### If the smaller register stays below B

The identity of the smaller register may switch arbitrarily often.
Whenever X is at least B, Y is below B. Apply the band argument
with F = B−1 and exchange axes. Both registers stay below (M+1)B.
Counting possible states yields

    h < M ((M+1) B)².

[Height.simultaneous](../../../Rule30/TwoColumnHeightBand.lean) proves that
any first halt taking at least this long must have a point where
**both** registers are at least B. Its companion
`decide_with_bound` only needs the small-register promise on
first-halt runs. Any effective way to supply such a B for every
input in a family would make that family's halting problem decidable.

## Four labels

A table halting outside the linear bound must contain all five
different instruction forms, including HALT. With M = 4 that is
impossible. [Height.four](../../../Rule30/TwoColumnHeightFour.lean) proves
40B stages suffice uniformly for the entire input square. This
covers all 2,825,761 tables at every entry label. The default B is
a power of two. The patch length is at most
`52(40B+2825761 B²)+1` sites, a bound on the layout, excluding
the time needed for input synthesis.

[Four.transfer and Four.required](../../../Rule30/TwoColumnHeightLong.lean)
give a lower bound of 6B stages for entry 0. Increment X and test
Y, returning to the increment on a positive exit. At zero Y start
decrementing X through repeated Y tests until X too is zero.
The depth is 2X+4Y+5, reaching 6B−1 at (B−1,B−1).
Optimality of 6B for the whole class remains open here.

## Reproduce

```sh
lake build Rule30.TwoColumnHeightLong
python3 -m unittest tests.python.two.test_two_column_height
python3 -m research two_column_machine 1 --transfer 1
```

At B = 2 there are 4,653 trials including idle blocks, 60,489
column ticks and 241,957 finite sites. Stage 10 contains no
candidate. Stage 11 contains twelve, one of which produces the
unique hit at tick 59,437. A first empty stage would have been an
incorrect cutoff.

`four_schedule` and `complete_four` take any valid four-label table
and starting state. The executable sieve rejects a prefix with a
repeating suffix when both loop displacements are nonnegative
and neither increasing axis took a zero exit on the loop.
[Height.skip](../../../Rule30/TwoColumnHeightSkip.lean) proves this
pruning criterion. Neither the sieve nor the encoder needs a
trajectory of the supplied machine.
