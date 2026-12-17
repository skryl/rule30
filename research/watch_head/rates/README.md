# Four growing amounts with a choice from the previous write

A single Rule 30 orbit holds four independently initialized natural
numbers A, B, U and V. **Every 736 ticks it increments one of U and V,
and one of A and B.** The other two retain their full values. All
four grow without bound. The choice between A and B repeatedly uses
the parity bits written in U and V. A separate payload of arbitrary
finite length returns intact at each visit.

One hand bit sets the initial order. Changing it at installation keeps
all four starting amounts and exchanges the long-term growth rates
of A and B. The total growth of each pair stays one unit per command.

## A run

```sh
make orbit_fast
python3 -m research watch_head_rates 3 5 9 10 --data 101 --compare 1
python3 -m research watch_head_rates 3 5 9 10 --data 101 --hand 1
python3 -m unittest discover -s tests -p test_watch_head_rates.py
```

| Tick | A | B | U | V | Hand | Next increments |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 0 | 3 | 5 | 9 | 10 | 0 | U and A |
| 736 | 4 | 5 | 10 | 10 | 1 | V and A |
| 1,472 | 5 | 5 | 10 | 11 | 0 | U and B |
| 2,208 | 5 | 6 | 11 | 11 | 1 | V and A |
| 2,944 | 6 | 6 | 11 | 12 | 0 | U and A |
| 5,888 | 9 | 7 | 13 | 14 | 0 | U and A |

At tick 736 the new U equals V. Their parity check selects A.
At tick 1,472 the new V and the retained U are both available. This
time the controller reads U alone and selects B. A **separate
diagnostic** flips only site 712 at tick 736. At tick 1,472 the two
lower record bits change from 11 to 00. There are no edits in the
table.

With only the initial hand changed, tick 5,888 instead gives
A=5, B=11, U=13, V=14. The initial rows differ at exactly site −22.

## What the controller computes

In the frame moving right one site per tick, the fixed 26-cell port
occupies rays −26 through −1. With the low site in the low bit,
the word is

```text
0x2dfde0 + X + 2Y + 4Q + 8R + 16S.
```

X, Y, Q and R are the respective parities of A, B, U and V. S is
the hand. The five sites and all 21 fixed bits are read back on
the same rays after 736 ticks. The [return map](../../../Rule30/WatchHeadRates.lean)
is

```text
C  = Q           when S=0
C  = [Q=R]       when S=1

X' = X XOR C                Y' = Y XOR (NOT C)
Q' = Q XOR (NOT S)          R' = R XOR S
S' = NOT S.
```

At S=0 the command increments U. The very next command compares
the resulting Q with the retained R. At S=1 it increments V.
Another U update then brings the next parity comparison, which
uses this written R. The [intervention proof](../../../Rule30/WatchHeadRatesEdit.lean)
changes only the freshly written upper site. On a Q change both
lower results reverse at the next visit. On an R change they agree
at the next visit and both reverse at the one after that. These
comparisons establish physical dependence. An edited parity alone
need not make a valid encoding of a different four-number state.

**When is the comparison exact equality?** Start at S=0 with either
V=U or V=U+1. After the U increment, U equals V or exceeds it by
one. Consequently parity equality is full equality in this phase.
It is the opposite of the equality before the increment. The
subsequent V increment restores the starting relation. The
[branch theorem](../../../Rule30/WatchHeadRatesEquality.lean) proves this
at every pair of visits. With an unrestricted gap, equal parities
can belong to unequal values. For example the starting pairs
(1,2) and (1,4) lead to the same choices.

## Growth and single-row decoding

The bit M = Q XOR R XOR S is invariant. In any four commands the
amounts increase by the following numbers of units.

| M | A | B | U | V |
| --- | ---: | ---: | ---: | ---: |
| 0 | 1 | 3 | 2 | 2 |
| 1 | 3 | 1 | 2 | 2 |

To encode the independent lengths, the design uses the
[372-cell hidden records](../../quad/hidden/README.md) on all nonnegative rays.
For lane i in 0 through 3, place a one in record 8a+i if that
lane's initial amount is a. The other records in that lane start
at zero. A spare list uses records 8k+7. A one at −27 marks the
left edge. The whole row is blank farther left and has a fixed
period-372 right exterior outside the finite data region.

At each visit the bank returns. [The proof](../../../Rule30/WatchHeadRatesRail.lean)
uses 32 passes of 23 ticks. In each pass a record exchanges its
two forms. The first 46 sites agree across the two forms. The
controller therefore has the same driving boundary for every
assignment to every lane.

For a [single-row observation](../../../Rule30/WatchHeadRatesDecode.lean),
find the leftmost one L. Put z = −27−L. Read X through S starting
at z−26. For lane i, look at sites

```text
z + 328 + 372i + 2,976k       for k = 0, 1, 2, …
```

through the first one. Let D be its physical coordinate minus
328+372i. With c the lane's rate in the table, compute

```text
b = floor((92D + (93c−92)z) / 273792).
```

The current amount is b or b+1, whichever matches that lane's
literal parity. The scale factors account for the 2,976 cells per
group and the 2,944 ticks per four commands. At visit n the marker
gives D = z + 2,976a and z = 736n. Thus b is a + floor(cn/4). The
[growth proof](../../../Rule30/WatchHeadRatesGrowth.lean) bounds every
intermediate value within one unit of this lower estimate. The
decoder uses neither the initial data nor a supplied command count.

## Scope and checks

The markers preserve independent offsets. The growing part of the
four distances uses a common displacement. The controller reads
parities, and its upper choices alternate. The two possible rate
assignments are fixed by M. There is no arbitrary full-width zero
test here and no route from the updated A or B back to a later
U-or-V choice. These limitations remain obstacles to universality.

Import [WatchHeadRatesEquality](../../../Rule30/WatchHeadRatesEquality.lean).
The namespace is `Rule30.HeadRates`.

| Results | Modules |
| --- | --- |
| `result`, `command`, `State.choice` | [Bits](../../../Rule30/WatchHeadRates.lean), [Rail](../../../Rule30/WatchHeadRatesRail.lean), [Amounts](../../../Rule30/WatchHeadRatesAmounts.lean) |
| `State.growth`, `State.unbounded`, `exteriors` | [Growth](../../../Rule30/WatchHeadRatesGrowth.lean), [Marks](../../../Rule30/WatchHeadRatesMarks.lean) |
| `State.payload`, `State.operation`, `State.parsed` | [Visit](../../../Rule30/WatchHeadRatesVisit.lean), [Decode](../../../Rule30/WatchHeadRatesDecode.lean) |
| `responsive`, `State.measured`, `State.active`, `State.reversed`, `State.branch` | [Edit](../../../Rule30/WatchHeadRatesEdit.lean), [Control](../../../Rule30/WatchHeadRatesControl.lean), [Equality](../../../Rule30/WatchHeadRatesEquality.lean) |

The [replay](watch_head_rates.py) samples ordinary light cones.
It checks the complete installed bank as well as the decoded values
at every visit. The [tests](../../../tests/python/watch_head/test_watch_head_rates.py) include
all 32 control states, independently moved markers, the single-site
comparisons, the parity limitation and a 64-command native run.
