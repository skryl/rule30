# A finite sign that the site 3 clock will stay in phase

On the [autonomous oscillator](../free/README.md), a match to
one fixed pattern proves **site 3 will keep its eleven-tick
rhythm forever**. Check every sliding block of 100 rows. Number
the rows of each block from 0 through 99.

* At site 3 read `10101111100` six times in rows 0 through 65.
* At sites 24 through 27 read `1010` from west to east in each
  of rows 33, 55, 77 and 99.

A match completes on row 99. The observer uses five fixed sites
and remembers selected readings. It needs no externally supplied
phase. Every match forces the next match exactly 22 ticks later
and this continues forever.

On every primed initial row, a match occurs eventually **if and
only if** the trajectory reaches the known neutral set at a trial
boundary. This leaves open whether a permanently quiet trajectory
can avoid the set forever. The site 3 word `11101` remains the
separate, single-column detector of a break.

## A pair differing at site 61

Use the usual western field, the following positive sites packed
low site first and zeros farther east. No intervention follows
initialization.

| Sites beginning at 1 | At rows 33, 55, 77 | At row 99 | Outcome |
| --- | --- | --- | --- |
| `0xfa49d7a5a8e` | `1010` each time | `1000` | Unique site 3 report at tick 164 |
| `0x10000fa49d7a5a8e` | `1010` each time | `1010` | Matches at ticks 99, 121, 143 and every 22 thereafter |

The two rows have identical readings of the entire six-cycle word
at site 3 and the first three four-cell patterns. Thus three such
patterns cannot replace the four in this test. On the breaking
row the seven-cell operands are

```
87 34 79 42 79 42 79 42 79 10 15 63 125
```

The last operand issues at tick 132. Site 3 then breaks 32 ticks
later. On the other row the operand at tick 99 is 42 and the
system has permanently entered the neutral set.

## Why the test works

The uninterrupted site 3 word gives the correct phase even
when the start of the block is unknown. Once a break occurs,
each interval of 45 readings contains an eleven-tick mismatch.
This excludes an earlier break. The opening four readings locate
phase zero, and the 66-tick segment excludes even the delayed
response to an issue in the first three cycles.

After three missed trials, [only 21 operands are possible](../free_wave/README.md).
Among them the four bits `1010` at sites 24 through 27 select
exactly 42. An operand of 42 forces a miss and another miss
eleven ticks later. Each reading therefore justifies the next.

The underlying capture bound needs just one earlier miss. Four
copies of operand 42, at spacing 22 and starting after a miss,
put the fourth row in the neutral set. For the proof, suppose
the fourth row were outside it. Work backwards over sites 21
through 42, allowing either value of the next unknown eastern
bit at every tick. The numbers of surviving states after each
eleven-tick interval are

```
31232  2352  2294  402  673  24  92  0
```

The final zero rules out any such prehistory. That earlier miss
matters. The row `0x77852bec612aa5a8e` alternates 42 and 79 for
eight trials starting at initialization, then issues at trial
11 and breaks at tick 153.

An immediate restriction follows for the [unbounded-delay
problem](../free_boundary/README.md). In a permanently
sensitive waiting trajectory, every group of four trials sampled
22 ticks apart after three misses must lack the stripe at least
once. Even an infinite backward history ending in a single exit
has this restriction on every group of four alternate snapshots.

## Checks

[Perch](../../../Rule30/QuickStopFreePerch.lean) proves `capture`.
[Sight](../../../Rule30/QuickStopFreePerchSight.lean) identifies the
physical stripe and [Clock](../../../Rule30/QuickStopFreePerchClock.lean)
proves alignment. In [Mark](../../../Rule30/QuickStopFreePerchMark.lean),
`Mark x t` uses the **start** of a block. `Mark.sound`,
`Mark.later` and `exact` give the permanent guarantee, the
recurrence and the converse. [Wall](../../../Rule30/QuickStopFreePerchWall.lean)
treats sensitive and backward histories. [Result](../../../Rule30/QuickStopFreePerchResult.lean)
checks the pair and both timing counterexamples.

```sh
lake build Rule30.QuickStopFreePerchResult
python3 -m research quick_stop_free_perch --validate
python3 -m research quick_stop_free_perch --seed 0x21a5a8e --cycles 150
python3 -m unittest discover -s tests -p test_quick_stop_free_perch.py
```

Python reports the **end** of the first matching block. A missing
report in a finite replay is inconclusive. Infinite behavior
follows from the Lean theorems.
