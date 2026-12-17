# The distance between crowded queue taps

The [Binary Queue clock](../../../Rule30/CompassQueueFast.lean) has an exact
restriction on the spacing of successive taps. It applies to every
header period and every rank. It gives a useful time interval for the
[parity head and receiver](../dual/README.md).

## The spacing rule

At rank j, compare the initial moving row to the row after
T = P · 2^j physical ticks. The rightmost differing site is tap j.
Let g(j) be the positive distance from tap j to tap j+1.
Write T = hq with h odd and q a power of two.

Suppose g(j) = 1. In a run of m successive gaps of two immediately
after this unit gap, the following statements hold.

* m < q.
* The next gap equals one **if and only if** m = q − 1.

A gap of three or more can end the run early. For example, at
T = 12 the compressed sequence 1, 2, 2, 2 must be followed by 1.
The sequences 1, 2, 1 and 1, 2, 2, 2, 2 are impossible there.
For q = 1 the next gap is immediately one. This sharpens the
[three-cell bound](../../../Rule30/TransitStrideTriple.lean) on successive
period doublings.

The [proof](../../../Rule30/QueueVetoStrideRun.lean) uses the XOR difference
D between two samples h physical ticks apart. D to the q-th power
compares samples T ticks apart. The tap changes and the site to its
east repeats. Call the complemented eastern trace C and the
complemented western trace Y. In the moving frame a single Rule 30
update XORs a cell with the OR of its two eastern neighbors.

After comparing the two updates T ticks apart, the tap's change
leaves exactly C as the difference in the OR terms. Summing h
consecutive physical updates gives the
[transfer identity](../../../Rule30/QueueVetoStrideTransfer.lean)

    D^(q+1) Y(t) = C(t) XOR C(t+1) XOR ... XOR C(t+h−1).

After a one-cell move, the new C is the complement of the old tap.
It has q-th difference constantly one. Each subsequent two-cell
move makes Y the new C. The transfer identity raises the order of
the last constant one by one plus the current half-period in
h-steps, because an odd sum preserves one. After m moves by two,
that order is q' − q + m where q' = 2^(m+1) q. The q'-th
difference of C vanishes. The next tap is adjacent exactly when
the order reaches q' − 1.

## A width-only delay

For any m ≤ 2^j the [total distance](../../../Rule30/QueueVetoStrideDensity.lean)
from tap j to tap j+m is at least **2m − 1**. Any second unit
gap in that interval has an intervening gap of at least three.
Partition ranks at 0, 1, 3, 11, 2059, and so on, each endpoint r
followed by r + 2^r. Each block can lose at most one cell from
the two-per-rank estimate.

For [every parity label](../../../Rule30/QueueVetoStrideResult.lean) with
one leading bit and n further bits, the physical head crossing
takes at least

    floor((16n + 15 − floor(log₂ n)) / 2)

ticks after release, using log₂ 0 = 0. For n ≤ 127 the lower
bound 8n + 7 holds too. The time bound depends on width alone.
It leaves a growing interval before the wave reaches the moving
head. It does not supply a way to find an arbitrary queue command
or a new local halting detector.

## Checks

```sh
lake build Rule30.QueueVetoStrideResult
python3 -m unittest discover -s tests -p test_queue_veto_stride.py
python3 -m research queue_veto_stride --width 15
```

The independent replay enumerates all 32,768 strips under each of
four clocks. Two use a blank exterior with periods 1 and 2. The
others use the [26-cell tile](../../../Rule30/HiddenTile.lean) with periods
17 and 34. On the 17-tick clock, 16,488 strips show two consecutive
unit gaps starting at rank zero. No even clock shows that pair.
Only gaps fully visible in each strip are tested. The unrestricted
claims use the Lean proof.
