# A quadratic first-halt cutoff at six labels

For six labels including HALT, let K be the least exclusive first-halt
bound shared by all programs at entry zero with initial X,Y below B.
For B positive the checked bounds are

    8B² − 4B + 3 ≤ K ≤ 6(14B + 175)².

[The upper bound](../../../Rule30/TwoColumnTransferBound.lean) applies at every
entry. [The lower bound](../../../Rule30/TwoColumnTransferDate.lean) uses one
fixed table. The growth rate is sharp. There is still a wide gap in
the constants.

[Six.start](../../../Rule30/TwoColumnTransferInput.lean) provides a finite
stationary Rule 30 simulation with no horizon for every machine with
at most six labels. [A smaller input](../column_sheet/README.md) also works
for any label count with at most one usable increment on each axis.

## What a later halt would require

[Transfer.six](../../../Rule30/TwoColumnTransferSix.lean) gives a necessary
condition for an exceptionally late first halt in a program with at
most six labels. Two disjoint loops must transfer units in opposite
directions. An example of their required form follows. The destinations
on the zero exits remain unrestricted.

```
A  INC X       go to B
B  DEC Y       positive to A, zero to u

C  INC Y       go to D
D  DEC X       positive to C, zero to v
```

The result also covers arbitrarily large control tables if each
register has at most one increment whose successor is a running
instruction. We call these increments usable. The restriction allows
any number of increments directly into HALT.

## Why these are the only remaining loops

Write M for the label count and let both initial operands be less
than B. In Lean the table index m is M−1. Above the [five-label
bound](../column_blind/README.md), a table with six labels has exactly
four instructions whose every exit is running, one instruction
entering HALT, and HALT. Each of the four has a different operation.
In particular, each register has a unique usable increment.

* [Two last crossings](../../../Rule30/TwoColumnTransfer.lean) of successive X
  levels use the same increment. If Y were zero both times, the
  segment could repeat forever by increasing X. Thus, whenever X
  rises seven levels, we have a crossing with positive Y followed
  by at least four running instructions strictly above its level.
* [The forced instructions](../../../Rule30/TwoColumnTransferPrice.lean)
  after the two crossings for X and Y constrain one another.
  An X increment followed by a decrement of X loses the new level.
  A self jump would run forever. A following Y increment would
  have to start its own rise, and the two instructions could only
  alternate or lose one of the new levels.
* Hence INC X leads to DEC Y. The [next positive exit](../../../Rule30/TwoColumnTransferRate.lean)
  either returns directly to INC X or reaches a second DEC Y.
  Exchange X and Y for the other direction.

## Two tests in one direction force a bound

Set k to 1 for the direct return or 2 for the second test. While
X is positive, group the [instructions](../../../Rule30/TwoColumnTransferCost.lean)
that pay for increases. The quantity kX+Y cannot increase across
a group unless the X increment starts with Y below k. Intermediate
values can exceed the value at entry by at most two.

[Transfer.positive](../../../Rule30/TwoColumnTransferDebt.lean) bounds the
total increase by ten. Crossing three thresholds four units apart
requires three distinct values of Y below k at the X increment.
A repeated Y with more X would keep the segment running forever.

If k = 2, starting this estimate again after the last X zero gives
2X+Y at most that earlier Y plus twelve, or at most its initial
value plus ten if no reset occurred. Apply the opposite estimate
after the last Y zero. [Simultaneous induction](../../../Rule30/TwoColumnTransferSlow.lean)
bounds 2X by 3B+48 and Y by 3B+36. No limit on the number of
transfers was assumed.

Consequently a first halt at or beyond the larger of the five-label
bound and M ((M+1)(2B+25))² would require both direct returns.
This uses the earlier [minimum height estimate](../column_height/README.md).
## Why the unit loops cannot evade the cutoff

Consider a segment that stays running with X+Y positive. Suppose it
starts and ends on the same axis at the same label, with at least as
many units at the end. The segment can then run again with the extra
units. [The lifting argument](../../../Rule30/TwoColumnTransferLift.lean)
tracks which register holds those extra units. On changing direction
the machine first goes around the transfer loop once per extra unit.
This costs exactly two additional instructions per unit. The control
and other register then agree with the original computation, with
the excess now on the opposite axis.

[Transfer.pump](../../../Rule30/TwoColumnTransferPump.lean) rules out such
a segment before a first halt. Repeating it would leave strictly
less time to halt after each repetition.

Take the final visits to the three totals one, two and three above the
starting sum before a proposed rise of five. Both following steps must
stay strictly above the visited level. An increment is necessary, and
the other register must be empty or the following decrement would
cancel it. Only two choices exist, one per axis. Two visits must
therefore agree on the axis and increment label with a larger balance
on the second visit. The pumping result forbids this.
[Transfer.ceiling](../../../Rule30/TwoColumnTransferMass.lean) bounds the
total by its starting value plus four, closing the last case.

## A family that needs quadratic time

Use u = E and v = B in the two loops above. Add E = DEC X with
positive exit D and zero exit HALT. Start at A. The first visit to E
has n = X+Y+1 and an empty Y. With k+1 units at E, a full trip through
both loops takes 4k+3 instructions and returns with k units. At zero a
single step reaches HALT. The first halt date is

    2n² + n + 2Y + 3.

The dates strictly increase between successive values of X+Y.
For a fixed sum they are two steps apart as Y increases. Thus
[Six.injective](../../../Rule30/TwoColumnTransferDate.lean) recovers both
operands in principle from one source date. Taking both operands B−1
gives the claimed lower bound for an exclusive cutoff.

```sh
lake build Rule30.TwoColumnTransferDate
```
