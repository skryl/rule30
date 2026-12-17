# Reading a running count with a fixed 17-cell word

For any finite binary input and any threshold k, watch ordinary
sites 0 through 16 for `01100011110101010`, in increasing site order.
This word appears if and only if the input contains at most k ones.
Each letter is one of two fixed physical blocks. The rest of the
initial row depends only on the length and the threshold.

The [earlier 65-cell comparison](../../forward_loom/scale/README.md)
already tests arbitrary thresholds with a fixed word. This version
shortens the detector and gives a uniform block code and a one-cell
intervention on a partially accumulated count. It takes more space
and time. It also extends the [eight-cell gate experiment](../clock_selector/README.md)
to comparisons without a lower-bound promise, using a different output
region. The eight-cell version allows a downstream Boolean program.

## A direct replay

All four inputs below use threshold one and the same two available
letter blocks. Every tick through 1,045,039 was examined, including
32 ticks after closure. The infinite silent case follows from the
proof. Positive times in this table are the first observed matches.

| Input | Report | Tick |
| --- | --- | --- |
| 00 | Yes | 1,039,403 |
| 01 | Yes | 1,045,007 |
| 10 | Yes | 1,045,007 |
| 11 | No | Never |
| 11 with the one-cell diagnostic below | Yes | 1,045,007 |

In the diagnostic, run `11` normally to tick 113,203. Clear the one
at site 262,125 and leave every other cell untouched. The resulting
pulse gets to the second letter at the date for a zero first letter.
The second letter is still a one. The same detector now reports.

[The intervention theorem](../../../Rule30/ClockLimitEffect.lean)
allows any nonempty prefix, any smaller count and an arbitrary
remaining word. At the separating threshold the original run stays
silent. Lowering a single generated high starts a pulse that gives
the earlier count's report. No intervention is used in the
comparison itself.

## Where the count lives

A test in the [period-34 pulse circuit](../../forward_loom/weave/README.md)
delays a match by 34 ticks. Each letter block contains 36 tests
and six turns. The turns restore the bit and return the waiting
clock to the same phase at the start of the next block. Each
147,312-cell block carries its input literally at offset 789
below the upper boundary. All changes between the two possible
blocks are confined to this one letter. The left background
alternates, with even sites high, and the right background is blank.

After m letters with i ones, the arrival time on the next boundary
ray is

~~~text
725 + 112608 m + 1224 i.
~~~

The pulse is absent earlier and the unused program is still cold.
[The boundary theorem](../../../Rule30/ClockLimitDelay.lean) checks
the physical event. A [state lower bound](../../../Rule30/ClockLimitStates.lean)
separates all m+1 counts in a prefix of length m using suffixes of the
same length at threshold m. Even an algorithm told the length of the
entire input must distinguish those m+1 possibilities after the prefix.

At the end, a fixed reset feeds an array of identical blocks. Each
block takes 1,095 ticks to move the pulse 1,401 rays, a net motion of
306 sites to the west. One point of delay therefore moves the meeting
with the detector by exactly four blocks. The input determines the
meeting point. The layout uses only a nominal time based on k.

For a late pulse, every detector observation up to the nominal time
lies inside the idle blocks. A [bitwise check](../../../Rule30/ClockLimitWord.lean)
excludes the marker there, including across every joint. The alternating
half-line closes the observation site permanently at the nominal time.
An earlier pulse has already supplied the detector word at a different
block boundary. See [crossing](../../../Rule30/ClockLimitCrossing.lean),
[closure](../../../Rule30/ClockLimitClose.lean) and
[the literal encoder](../../../Rule30/ClockLimitResult.lean).

## Signed updates and the remaining gap

The same detector also works with the [signed register](../grid_delay/README.md).
[Register.report](../../../Rule30/ClockLimitRegister.lean) compares
a finite list of signed updates with a binary query. Each update
supplies successive digit changes. Rule 30 makes the successive
prefix parities and accumulates their weights. For a nonnegative
register, a query of zero gives a physical zero test.

The number of distinguishable values increases with the length of
the input. Each run still has a predetermined finite program and a
latest delivery time. The result does not let the computed test
choose a new instruction on an indefinitely reused register.

## Reproduce

~~~sh
lake build Rule30.ClockLimitRegister
python -m research.general.clock_limit.clock_limit 1 00 01 10 11 --after 32
python -m research.general.clock_limit.clock_limit 1 11 --reset 1 0 --after 32
CLOCK_LIMIT_FULL=1 python -m unittest tests.python.general.test_clock_limit
~~~

The C++ replay advances ordinary Rule 30 using packed cells. Bit
zero represents a site moving right by one per tick, so the observer
subtracts the tick from its packed index to remain physically fixed.
Cells outside all remaining past cones are omitted. The optional
`--python` uses integer arithmetic instead. Neither observer computes
a score or looks up an expected arrival date to recognize the word.
