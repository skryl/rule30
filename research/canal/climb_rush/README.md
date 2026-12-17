# Four independent timing pins on a Climb strip

One fixed column reports the first active request. Each request occupies
**one literal input cell**. There are five outcomes, including silence
forever. The four inputs never have to be inspected together by the
encoder. A [block-coded variant](../climb_choice/README.md) allows arbitrarily
many requests with more cells per input.

Pick any n ≥ 1. Start with the [idle strip](../climb_return/README.md)
for n+1 cycles. Its western background is the period-533 Canal field
through zero. Its eastern continuation past site 107n+200 is blank.
Write four independent bits at the following sites in this blank region.
Watch only site 0 on every tick from zero.

| Inputs | First active site | End of first vertical 000 | Example for n=3 |
|---|---:|---:|---:|
| 1??? | 139n+204 | 403n+649 | 1,858 |
| 01?? | 139n+227 | 403n+675 | 1,884 |
| 001? | 139n+232 | 403n+714 | 1,923 |
| 0001 | 139n+274 | 403n+753 | 1,962 |
| 0000 | None | Never | Never |

A second detector, vertical `00` at site −7, reports thirteen ticks
later on every positive run. The preceding 3n fresh link repairs take
place on all sixteen runs.

## Why the first request wins

At time 16n the [idle row](../../../Rule30/CanalClimbRushLast.lean) has 200
specified cells east of b = 123n. It will finish repairing the next
three links in sixteen more ticks. A leading high in the blank interval
moves west by one site per tick. The sites west of its path agree with
the idle orbit by locality.

The [moving front](../../../Rule30/CanalClimbRushFront.lean) carries a short
word. With the leading site as the low bit, advancing a tick computes
`(z << 2) XOR (z OR (z << 1))`, truncated to the chosen width. After
sixteen ticks the first request gives `0x2713` on fourteen cells.
The second and third each give `0x113` on nine cells. The second sees
either 1 or 33 initially, since the third may lie only five sites behind.
Both reach exactly the same word. Every word repeats in this frame
after another sixteen ticks. Arbitrary later bits cannot change it.

At 16n these fronts begin at b+204, b+227 or b+232. Separate
[certificates](../../../Rule30/CanalClimbRushReports.lean) allow either unknown
eastern bit on every tick. They give a canonical packet at b after
648, 674 or 713 ticks. The last request alone uses the original
single-pin sender after one more complete repair cycle. All packets
travel back by 41 sites every 129 ticks. The all-off input leaves the
idle strip untouched and it locks permanently.

[Board](../../../Rule30/CanalClimbRushBoard.lean) proves literal initial cells
and equality everywhere else. [Timing](../../../Rule30/CanalClimbRushTiming.lean)
proves the first dates, infinite silence and both detector equivalences.

This is an autonomous choice of return time on a finite board.
The four requests are supplied at initialization. A general queue
sender still needs a runtime cause for a request without a last
programmed opportunity.

```sh
lake build Rule30.CanalClimbRushTiming
python3 -m research canal_climb_rush -n 3 0011
python3 -m unittest discover -s tests -p test_canal_climb_rush.py
```
