# Reusing a controller after a delay

The [exchange construction](Rotate.md) has two unbounded registers.
Its original return condition asks for the exact two new controllers.
There are now two weaker Lean criteria. One accepts a controller
whose **combined** output agrees after an extra sweep. The other lets
us change the entire encoding from label to label and use a finite
sequence of intermediate matches and partial sweeps.

Both prove equivalence to two-counter termination **if** the program
has a fixed table passing the checks. We have no such table for a
universal program. These are theorems about the binary five-appendant
source. They supply no new Rule 30 alarm.

## What the new acceptance test allows

An exchange first processes every symbol, then consumes just the
leading population and its controller to put the other register at
the head. Suppress the common leading population. The rest has form

```
actual          A    2^(m x)    B
target          C    2^(m x)    D
```

Here `2` designates a high residue, `m` is the selected multiplier,
and `x` is the quotient becoming passive after the exchange. In the previous requirement
`A=C` and `B=D`. The new [joint test](../../../Rule30/BobbinLogicTailArrivalExchange.lean)
retains the two cursor histories. It compares the full result of
`send 0` on the **whole** displayed words only at `x=0` and `x=1`.
A run of twos preserves its input cursor. Equality at these samples
therefore implies equality for every `x`, including when the internal
boundaries disagree. Equality of the normalized result implies equality
at every entering cursor.

[The shift example](../../../Rule30/BobbinLogicTailArrivalShift.lean)
proves this accepts new cases for either arm of every exchange code.
The word `301333` has five threes and the same one-sweep result as
`2`. For any positive `k` we can change the next pair of controllers
as follows.

```
old middle      M (301333)^k         old last      T
new middle      M                    new last      2^k T
```

Neither controller agrees separately after normalization. After one
sweep the extra block can pass through the passive run of twos. The
result agrees on every register size. This permits unbounded movement
of the internal boundary. A single transition with this freedom still
needs to be joined to its successors in a closed table.

[Exchange.cm2](../../../Rule30/BobbinLogicTailArrivalCycle.lean) proves
that a table satisfying these joint tests works without a runtime bound.
The [native search](AffineTest.md) still applies to this special case
because it uses only the two prescribed cursor histories.

## Why delayed agreement preserves nonhalting

For finite arithmetic a common future state can suffice. With an infinite
counter run, the proof must also exclude a dead source pretending to
execute infinitely many transitions.

[Arrival.Ahead](../../../Rule30/BobbinLogicTailArrival.lean) records a
lower bound on the decrease in remaining sweeps to exhaustion. Suppose
`a` and `b` agree after `i` and `j` sweeps respectively. If `i>j` and
`a` still has a high after `j` sweeps, then exhaustion of `a` by sweep
`k` forces exhaustion of `b` by sweep `k−1`. In the other direction,
draining `b` guarantees that `a` drains. A partial sweep never increases
the remaining sweeps. Strict decreases can consequently be combined
with arbitrary partial sweeps. On an infinite computation the remaining
sweep count cannot be a finite number at the start.

## Checking alternative clocks

[Arrival.audit](../../../Rule30/BobbinLogicTailArrivalMachine.lean)
is an executable Boolean check on a proposed finite table. Each label
has an initial write cursor and five words

```
L    U^count(x)    M    V^count(y)    R
count(0) = 0
count(n+1) = 5 count(n) + 1
```

These parameters can differ between labels. For each branch provide a
list of [moves](../../../Rule30/BobbinLogicTailArrivalRoute.lean).

* `meet` verifies a strict asynchronous transition to a chosen frame.
* `sweep` checks ordinary equality with a frame after a given delay.
* `front` processes the left flank and appends its descendants.
* `exchange` processes the first population and surrounding flanks,
  exposing the other population. The first unit must preserve the
  cursor in this move. Grouping five copies together achieves this
  on a positive branch.

A continuing instruction needs at least one strict move and must restore
the register order at the next label. A stop instruction checks that its
frame becomes free of highs.

[The finite grid proof](../../../Rule30/BobbinLogicTailArrivalGrid.lean)
covers unbounded counters. For a proposed strict meeting after `i>j`
sweeps, it checks both coordinates from zero through
`ceil(2 i / 3) + 1`, including the liveness test. If the repeated
units leave all needed cursor histories unchanged, three corner samples
suffice. These are proof checks on the installed words. The source never
calls the checker while running.
