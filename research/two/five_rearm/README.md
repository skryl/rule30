# A physical borrow launches the next geometric countdown

Import `Rule30.TwoFiveRearmEdit`. Names below are in
`Rule30.Two.Feedback.Five`.

**`Rearm.forever`** gives a single ultimately periodic Rule 30 input
for any countdown length N and any base-four width k+1. Its geometric
countdowns and signed operations continue indefinitely. Each final
borrow is the *actual* starting cell of the next countdown. Toggling
that one cell at any return reverses every future final decision and
borrow [`Rearm.switch`](../../../Rule30/TwoFiveRearmEdit.lean).

The loop carries one bit. The next operand and length are supplied by
the lower tape. For the infinite alternating example each operand
opens at zero. The changed multi-digit amount is observable at the
output of that operation. The next operation starts with a fresh
operand. This leaves the problem of feeding back a mutable, unbounded
counter and selecting instructions.

## One command

At the origin write any bit q with a one at the next site to its
right. The higher cells are unrestricted. On the left, prescribe
`Command(count=N, k=k, a=A)` with 0 ≤ A < M = 4^(k+1).

* There are N+1 signed openings. All but the last hold the signed
  operand at 1. The last trigger h equals 1−q, and the operand closes
  at 1−h.
* At the final opening A receives a conditional subtraction. Its
  result A′ satisfies A′ + h = A + M b, with b = h [A=0].
* The cell b and its right neighbor 1 start the next command. Every
  ray below them can hold a specified continuation. No part of the
  lower tape depends on q.

The proof of [`Rearm.Step`](../../../Rule30/TwoFiveRearmTransfer.lean)
identifies the raw reads, transfer and output guard. The opening and
closing digits are sampled at the staggered dates in
[the joint-zero transfer](../five_joint/README.md).

| Quantity | Value |
|---|---|
| Time T | 5973 + 129280 N + 8 k |
| Rays consumed W | 5420 + 116352 N + 16 k |
| Physical output site T−W | 553 + 12928 N − 8 k |
| Signed opening i | 43 + 129280 i |
| Trigger relative to each opening | 5911 |
| Signed result relative to each opening | 5922 |
| Final borrow and guard | Tick T, sites T−W and T−W+1 |

## Selecting a marker

In the moving frame, use ray coordinates with the input at
P = 5586 + 116352 N. Thus ray j at tick t is physical site j+t−P.
Place the following 82-bit word just before P, packed with the lowest
ray in the low bit.

```
360238933963394386779537
```

From ray 201 to the word, use the period-101 stock at phase 15.
The [finite certificate](../../../Rule30/TwoFiveRearmBand.lean) propagates a
170-cell interval with an arbitrary right exterior. In both cases
the first discrepancy becomes a valid right-moving marker.

| Input | Marker tick | First discrepancy | Stock phase |
|---|---|---|---|
| q=0 | 43 | P−65 | 58 |
| q=1 | 22 | P−36 | 37 |

The q=0 marker reaches the final signed collision on time. For q=1
the [later phase](../../../Rule30/TwoFiveRearmLane.lean) still shields the
entire signed gate at its read tick. The fixed lower program makes
this comparison after *any* prescribed N. No zero schedule or
external intervention is required.

The [loader](../../../Rule30/TwoFiveRearmLoad.lean) inverts the signed
control onto rays 184 through 200 for tick 43 and the arbitrary
operand onto rays 166−16k through 183 for the final opening.
Independence below the outgoing borrow lets a single inverse install
the next tape before seeing q.

## Infinite programs and periodic inputs

[`Guarded.execute`](../../../Rule30/TwoFiveGuardedStream.lean) applies to any
prescribed sequence of guarded tiles, including mixtures of arithmetic
commands. It returns the physical observations at every stage of the
same orbit. To obtain the bit at negative site −m, compile the first
m operations. Each operation protects at least one site of its prefix,
so longer compilations give the same bit there.

[`Guarded.periodic`](../../../Rule30/TwoFiveGuardedPeriodic.lean) proves
eventual left periodicity for every ultimately repeating instruction
sequence. The right side above the guard is zero. For a repeating
block, a lower half-line at time T equals its original value shifted
by W. Left permutivity determines a new site to the left from a
window of L = max(W, 2T) sites. Two equal windows certify the entire
tail. After W sites, the sum of preperiod and period is bounded by
2^L. Both initial bits share this tail. The bound can be very large.

[`Rearm.periodic`, `single` and `right`](../../../Rule30/TwoFiveRearm.lean)
specialize these results to the endless alternating subtraction.
`Guarded.Alarm.pulse` supplies a fixed detector at the end of a finite
composition.

## Reproduction

```sh
lake build Rule30.TwoFiveRearmEdit
make preload_fast orbit_fast
python3 -B -m unittest discover -s tests -p 'test_two_five_rearm.py' -v
```

```python
from research.two.five_rearm.two_five_rearm import Command, replay

ds = [Command(0, 3, 0), Command(1, 3, 0),
      Command(0, 3, 0), Command(0, 3, 16)]
for bit in (0, 1):
    print(replay(ds, bit, right="0111", target="1010001"))
print(replay(ds, 0, flip=(5997, 529)))
```

Each Python replay samples one uninterrupted light cone. The four
inputs are read at (tick, site) pairs (0, 0), (5997, 529),
(141274, 13986), (147271, 14515). Initial bit 0 produces closing
amounts 255, 0, 255, 16. Initial bit 1 produces 0, 255, 0, 15.
Flipping just site 529 at tick 5997 in the first run preserves the
first result and gives the second run's remaining three results.
The raw sampler reports a site before applying an edit on that tick.
The finite replay uses only the needed prefix of the lower program.
The unbounded claim is the Lean theorem.
