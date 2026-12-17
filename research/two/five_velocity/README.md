# A physical borrow selects growth and returns to the origin

Import `Rule30.TwoFiveVelocityEdit`. All names below are in
`Rule30.Two.Feedback.Five`.

A single input cell can select a spatial magnitude of zero versus
unbounded linear growth on one common period-101 background. A separate
recurrent construction tests this magnitude after any chosen positive
number of steps, feeds its zero cell into a second subtraction, and
returns the resulting borrow to **physical site zero**. The recurrent
input is ultimately periodic on the left and blank past site one.

## Choosing a velocity

At the origin place q followed by a one. Higher cells are unrestricted.
Immediately to the left use the following 156-bit word, packed with
the lowest site in the low bit.

```
6805201953411600881478054024589446163854737619
```

The [finite certificate](../../../Rule30/TwoFiveVelocityBand.lean) gives
different Compass fronts at tick 78. Relative to the moving ray −143,
a westward front starts at zero if q=0. An eastward front starts at
−5 if q=1. A common inverse supplies the stock to their left.
Over 820 ticks the two fronts advance −940 and −738 rays respectively.
Their relative motion is one unit of 202 cells per observation.

For every i>0, [`Velocity.grow`](../../../Rule30/TwoFiveVelocity.lean)
gives a Compass record at tick 78+820i, physical site −65−120i.
The record encodes i if q=1 and zero if q=0. Its cell at offset 3
is the zero flag. The same initial row works at every i.
`Velocity.exterior` proves agreement with the stock at j−715 for
every j below −2028. Direct inversion trims the variable part of
the negative half-line to 436 cells in Python.

[`Velocity.unbounded`](../../../Rule30/TwoFiveVelocityRun.lean) allows an
arbitrary finite sequence of guarded operations, including
[arithmetic commands](../five_rearm/README.md), before this motion.
`Velocity.journey` instead launches a chosen Compass instruction
stream with the computed bit as its initial count. A finite
instruction stream again admits period-101 stock outside a finite
region.

## Arithmetic return

Fix two operands A and B of respective base-four widths k+1 and l+1.
Write M=4^(k+1), N=4^(l+1). Their countdown lengths are u and v.
Choose any positive growth limit m.

1. The first subtraction writes A′ + (1−q) = A + M b. Its borrow b
   is the actual input to the velocity choice.
2. For every i from 1 through m the measured value is i b.
   The [four-tick reader](../../../Rule30/TwoFiveVelocityRead.lean) accepts
   either low nine-bit word, 317 for zero or 469 for positive.
   It uses one extra ray on the left. At the last observation its
   output equals the zero cell and has a true right guard.
3. The second subtraction therefore writes B′ + b = B + N c.
   A string of one-tick guarded copies takes the final borrow c
   back to the origin.

[`Stationary.trace`](../../../Rule30/TwoFiveVelocityBorrow.lean) certifies
all intermediate records and both signed subtraction traces.
`Trace.pulse` locates the physical zero flag. `Trace.decrement`
combines the two staggered writes into a single arithmetic equation.

```
A′ + M B′ + (1−q) = A + M B + M N c
c = (1−q) [A=0] [B=0]
```

The compensating westward steps number
1044+12928(u+v)−8(k+l)−120m. If necessary, extend v until this is
nonnegative. The full return has duration and ray width
T = 13072 + 142208(u+v) + 700m.
[`Stationary.Loop.ready`](../../../Rule30/TwoFiveVelocityLoop.lean)
supplies the next complete operation at each tick T i.
`Loop.periodic` gives a common left preperiod a and period r
beyond T cells with a+r ≤ 2^(2T). The bound is large. The executable
compiler generates just the finite suffix needed for an exact cone.

When A=B=0 the bit alternates. One edit at the origin on any return
reverses every future growth choice and borrow
([`Stationary.switch`](../../../Rule30/TwoFiveVelocityEdit.lean)).
The tape refreshes A, B and m each round. Only the guarded bit
persists as state across the returns. Thus the recurring construction
still needs a way to reuse the changed multi-digit operands or
choose the next interval from a live magnitude.

## Reproduce

```sh
lake build Rule30.TwoFiveVelocityEdit
python3 -m unittest discover -s tests -p test_two_five_velocity.py -v
```

Build `orbit_fast` and `preload_fast` to include the larger cone
tests. [The Python replay](two_five_velocity.py) samples all
observations on a single raw Rule 30 cone.

```python
from research.two.five_velocity.two_five_velocity import Loop, growth, replay

assert growth(1, 5) == (1, 2, 3, 4, 5)
d = Loop.tuned(0, 0, 3)
assert d.period == 15172
runs = replay(d, 0, 3)
assert [r.counts for r in runs] == [(1, 2, 3), (0, 0, 0), (1, 2, 3)]
assert [r.outgoing for r in runs] == [1, 0, 1]
```
