# Recovering a clock break after the fact

Read any **eleven consecutive ticks at site 1** of the
[site 3 oscillator](../free/README.md). Look for four consecutive
zeros anywhere within those eleven samples.

* If `0000` occurs, the site 3 break happened strictly before the
  block started.
* Otherwise the break had not happened before the start. It can
  occur during that block or later, or never occur.

No starting phase or earlier observations are needed. This
recovers the result indefinitely after the event. It works for
the six-cell entrance and the twenty-cell entrance, with any
eastern tail. There are no interventions.

## Short alarms

Let T be the first extra high at site 3. Read spatial words
from west to east. Every event in the table occurs exactly once
on a positive trajectory and never on a negative one.

| Tick | Observation |
| --- | --- |
| T | Site 3 completes `11101` in time |
| T + 2 | Sites −1 through 1 show `111` |
| T + 3 | Sites −1 through 2 show `0000` |
| T + 3 | The two separated sites −33 and 2 are both low |
| T + 4 | Sites −1 through 1 show `100` |
| T + 5 | Site 0 has its single extra high |
| T + 6 | Site 0 completes `010` in time |

The instantaneous tests require no history. The three-sample
test at site 0 requires no phase reference. Site 0 follows
`11000011111` throughout the trajectory with that one exception.
Every site strictly west of zero keeps the original periodic
field even during the pulse. The site 3 rhythm
has a [permanent loss of period eleven](../free/README.md).

On input `0x21a5a8e`, T is 1385. The eleven samples at site 1
starting at 1385 contain no four zeros. The block from 1386
through 1396 contains them. So does every later block.

## The three central columns

The following words are in increasing time order. The middle
column of the table shows the one exceptional eleven-tick cycle
starting at T + 1. The two outer columns show cycles before and
after it. Cycle boundaries start at tick zero and repeat every
eleven ticks.

| Site | Before | Exceptional cycle | After |
| ---: | --- | --- | --- |
| 0 | `11000011111` | `11001011111` | `11000011111` |
| 1 | `00011110101` | `01000110000` | `00011110000` |
| 2 | `11110000100` | `01000101111` | `11110101111` |

On a negative trajectory the first column of words repeats
forever. On a positive one all three sites agree with their
final rhythms from T + 6 on. At site 1 the first four zeros
start at T + 8. All subsequent starts are exactly the times
at least T + 8 with residue 7, 8, 9 or 10 modulo 11. An
eleven-tick block offers eight possible starts, giving the
first test above.

## Restrictions on a repeating east

Take two neighboring cells j and j + 1, with j nonnegative.
At each tick encode `00`, `01` and `1?` as 0, 1 and 2. A high
on the left allows the right reading to be discarded.

For j at most J, **15 + J consecutive readings determine j
and the starting time modulo 11**. This is uniqueness across
all armed input rows, even when comparing different inputs.
The claim is about identifying the location and clock phase.
It does not reconstruct the entire input.

Rule 30 lets us move one step west from a matching pair of
these records, losing one tick. Equal readings determine
both the current left cell and the OR of the pair. The next
left cell therefore determines the cell just to the west.
If the locations differed, we could match site 0 to a strictly
western location for fifteen ticks. Every such block at zero
contains six consecutive highs. No strictly western column
ever contains them. For equal locations, the eleven-tick
clock at zero distinguishes the phases despite the possible
extra high.

Consequently, if the pair at j agrees with itself p ticks
later for **25 + 2j consecutive comparisons**, with p positive,
then

```
p is divisible by 11
11 (j + 1) ≤ 3^p
```

The argument moves the comparisons west to all positions
0 through j. At each take the first p digits at eleven starting
phases. A duplicate would extend by periodicity to a long
enough match to violate uniqueness. All these records must
fit in the available ternary words.

Even distinct positive periods p and q at the two sites
would give a common period pq. In particular, once
`3^(b*b) < 11*(j+1)`, the two sites cannot both settle to
periods at most b. This holds for every armed trajectory,
including a permanently quiet one. It permits increasing
periods farther east and does not decide whether an
[arbitrarily late first break](../free_boundary/README.md)
is possible.

## Verification

In `Rule30.Quick.Stop.Free.Trace`, [past and port](../../../Rule30/QuickStopFreeTraceStatus.lean)
prove the eleven-sample test. [Trace](../../../Rule30/QuickStopFreeTrace.lean)
gives the exact site 0 pulse and [Wall](../../../Rule30/QuickStopFreeTraceWall.lean)
proves western protection. [Panel](../../../Rule30/QuickStopFreeTracePanel.lean)
and [Cue](../../../Rule30/QuickStopFreeTraceCue.lean) check the three columns
and the instantaneous tests. [Strip](../../../Rule30/QuickStopFreeTraceStrip.lean)
proves `identify`. [Count](../../../Rule30/QuickStopFreeTraceCount.lean)
gives the finite bounds and the exclusion of bounded periods.

```sh
lake build Rule30.QuickStopFreeTraceStatus
python3 -m research quick_stop_free_trace --validate --radius 26
python3 -m unittest discover -s tests -p test_quick_stop_free_trace.py
```

Python reports the start of the first positive memory block,
so evaluation requires ten further ticks. An absent report in
a finite run does not establish permanent silence.
