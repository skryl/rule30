# A variable interval controls a second physical write

A [timed arithmetic return](../five_resume/README.md) can change a separate
data bit while keeping a guarded copy of the controlling borrow.
The same tape works on both branches. The target and two additional
data bits are independent of the borrow.

Import `Rule30.TwoFiveVelocityCarryLive`. The names below belong to
`Rule30.Two.Feedback.Five.Arrival.Carry`.

## Five output cells

First take a direct Compass record at the origin with magnitude
max(0, 2304m−8), for any natural m. Use `tape a b c` on the
7,572 negative sites immediately preceding it. All other material
outside the record is free. Let t=6604+517120m and j=t−7569.
[`Loaded.send`](../../../Rule30/TwoFiveVelocityCarry.lean) gives these
simultaneous physical cells at t.

| Site | Value |
|---|---|
| j−3 | a XOR ([m odd] AND NOT c) |
| j−2 | b |
| j−1 | c |
| j | [m>0] |
| j+1 | 1 |

For a=0, b=1, c=0 and m either zero or odd, sites j−3 and j hold
two copies of the decision. Both have a true right neighbor. For
positive even m, site j still holds one but the first copy stays
zero. Thus the payload measures more than whether the interval was
nonzero.

## One orbit starting with subtraction

[`arithmetic`](../../../Rule30/TwoFiveVelocityCarryLive.lean) starts with a
[guarded conditional subtraction](../five_rearm/README.md) of arbitrary
base-four width. The bit at the input origin is q. The actual final
borrow h equals (NOT q) AND [operand=0]. For a chosen positive m,
the growth phase then produces the record for index 0 if h=0,
or m if h=1. At the output, the first cell has become

```
a XOR (h AND [m odd] AND NOT c).
```

The other four cells read b, c, h, 1. In particular, for odd m
the operation is a Toffoli write with one active-low control.
Both initial patches have blank tails and differ only at the origin.
The proof covers all signed openings of the first subtraction,
all intermediate growth records and the signed writes of the
second countdown. `physical` gives the absolute output time and
positions. This is a finite two-operation construction. It does
not give an indefinitely recurrent three-bit store.

## Why the extra write occurs

The [full restoration bound](../../../Rule30/TwoFiveVelocityRestore.lean)
for a three-cell payload takes eight countdown passes. Here the
return is sampled after just four. On the 22 rays 179 through
200 at stock phase zero, consider the word

```
434656 + (a XOR b) + 2 [b=c] + 4 [NOT c].
```

Four passes return the same word except for toggling its lowest
bit exactly when c=0. [`travel`](../../../Rule30/TwoFiveVelocityCarryOrbit.lean)
iterates this rule through m four-pass groups. The arithmetic
header, two guard-producing cells and three data cells all
belong to this strip. No lower cells affect its evolution.

The [packed certificate](../../../Rule30/TwoFiveVelocityCarryTable.lean)
splits each 517,120-tick check into 32 blocks of 16,160 ticks.
The Lean kernel checks all 32 blocks in parallel by packing each
22-cell strip followed by 202 stock cells. Each 101-tick
evolution has room for its whole cone. The
[lane proof](../../../Rule30/TwoFiveVelocityCarryCheck.lean) turns the
packed calculation into a chain of individual transitions.
At the final collision, the signed decrement 3→2 and the two
possible front profiles yield the five-cell observation above.

## Reproduction

```sh
lake build Rule30.TwoFiveVelocityCarryLive
python3 -m unittest discover -s tests -p test_two_five_carry.py -v
```

With `orbit_fast` and `preload_fast` built, the following longer
replay follows the subtraction and growth in one raw cone.

```python
from research.two.five_carry.two_five_carry import arithmetic
from research.two.five_rearm.two_five_rearm import Command

for q in (0, 1):
    print(arithmetic(Command(0, 3, 0), 1, 0, 1, 0, q))
```

```text
(1, Signal(tick=2412519, site=241099, after=2, flag=1, guard=1, tape='110'))
(0, Signal(tick=1895399, site=-276021, after=2, flag=0, guard=1, tape='010'))
```
