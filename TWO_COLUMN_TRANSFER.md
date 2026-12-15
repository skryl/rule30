# The two transfer directions on a long first-halt path

[Transfer.six](Rule30/TwoColumnTransferSix.lean) gives a necessary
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
bound](TWO_COLUMN_BLIND.md), a table with six labels has exactly
four instructions whose every exit is running, one instruction
entering HALT, and HALT. Each of the four has a different operation.
In particular, each register has a unique usable increment.

* [Two last crossings](Rule30/TwoColumnTransfer.lean) of successive X
  levels use the same increment. If Y were zero both times, the
  segment could repeat forever by increasing X. Thus, whenever X
  rises seven levels, we have a crossing with positive Y followed
  by at least four running instructions strictly above its level.
* [The forced instructions](Rule30/TwoColumnTransferPrice.lean)
  after the two crossings for X and Y constrain one another.
  An X increment followed by a decrement of X loses the new level.
  A self jump would run forever. A following Y increment would
  have to start its own rise, and the two instructions could only
  alternate or lose one of the new levels.
* Hence INC X leads to DEC Y. The [next positive exit](Rule30/TwoColumnTransferRate.lean)
  either returns directly to INC X or reaches a second DEC Y.
  Exchange X and Y for the other direction.

## Two tests in one direction force a bound

Set k to 1 for the direct return or 2 for the second test. While
X is positive, group the [instructions](Rule30/TwoColumnTransferCost.lean)
that pay for increases. The quantity kX+Y cannot increase across
a group unless the X increment starts with Y below k. Intermediate
values can exceed the value at entry by at most two.

[Transfer.positive](Rule30/TwoColumnTransferDebt.lean) bounds the
total increase by ten. Crossing three thresholds four units apart
requires three distinct values of Y below k at the X increment.
A repeated Y with more X would keep the segment running forever.

If k = 2, starting this estimate again after the last X zero gives
2X+Y at most that earlier Y plus twelve, or at most its initial
value plus ten if no reset occurred. Apply the opposite estimate
after the last Y zero. [Simultaneous induction](Rule30/TwoColumnTransferSlow.lean)
bounds 2X by 3B+48 and Y by 3B+36. No limit on the number of
transfers was assumed.

Consequently a first halt at or beyond the larger of the five-label
bound and M ((M+1)(2B+25))² would require both direct returns.
This uses the earlier [minimum height estimate](TWO_COLUMN_HEIGHT.md).
The two unit loops are the remaining case for a uniform six-label
cutoff.

```sh
lake build Rule30.TwoColumnTransferSix
```
