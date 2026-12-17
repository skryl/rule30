# A stationary receiver for the growing Chime tail

Alto keeps the alarm on site −8720 indefinitely. For every literal
SparseTag tape, the same finite temporal predicate reports **every**
marked second head of the converted Chime run, in order. It checks
each ordinary Rule 30 tick. The tape size, the number of turns, the
launch phase and the date of the handoff are absent from the predicate.
The three columns for reading both live heads and the mark also stay
fixed after the handoff.

## What the installation supplies

Let m be the number of Duet digit pairs and n = 6m+1. The patch prepares
the ordinary paired Queue turns 0 through n. The final turn consumes a
zero letter. Its input selector equals the selector at the first
generated one. At T = 149221n+9184 the outgoing 256 cells meet a fixed
25-cell spacer, 0x474837 in low-site-first order, immediately east of
a Mast wall at phase 8. This is part of the original Rule 30 orbit.
The boundary is never set during execution.

Every input has the same period-728 left exterior, read from the
second western cell of Mast phase 1 and continuing west. The right
exterior is zero. To certify this, pull the wall back through the
entire computation. A synchronizing 010 in each chosen block resets
the two-cell inverse recurrence. Two temporal phases are a shift by
312 sites across the periodic part. The resulting finite patch has
at most 487021+7759492(24|w|+7) cells on input w. This loose linear
bound includes the alignment margin.

## The stationary transition

Write R(t) for site −8720 at tick t. Call t a break if R(t) differs
from R(t+14). Every earlier Queue turn has a break at its anchor plus
54. The final anchor has its own break at T+54, regardless of selector.
Afterwards the column follows one of two phase words forever.
`Alto.Covered.final` proves that a break followed by 149221 ticks with
no further breaks occurs exactly at T+54.

The following are the two raw stationary cycles read from phase 0.

| Selector at the final Queue turn | Column word |
| --- | --- |
| 0 | 10000000001110 |
| 1 | 10111000100101 |

The finite clock test matches the last 149246 samples against a
specified ending phase of a repeated cycle. All 28 choices of cycle
and phase are distinct. An earlier match would cover a break. After
this initial wait the phase is determined by the samples themselves.

## Reading and reporting

Launch when either cycle ends at phase 12, 3 or 8. Read a from
site −8720 now, then wait one tick if a is high or three if low.
Read b at −8730 and the mark at −8722. The mark equals a AND b.
Launches begin at T+149300 and recur in triples with offsets 0, 5
and 10 every 14 ticks. The operands are 010, and the first selector
is the complement of the next two. In triple k counted from zero,
the Chime tape at the middle launch has length 64(k+2).

The alarm needs only R. For the productive tail, report when the high
cycle ends at phase 4. For the earlier stream, at tick t+91 report
if R(t+77) is low, R(t+91) is high, and some Ping test of depth 1,
2, 3 or 4 succeeds at t. A depth d test requires t at least (d+1)P,
with P = 149221, and reads the following four bits.

| Tick | Required R |
| --- | --- |
| t | 0 |
| t−793 | 0 |
| t−793−dP | 1 |
| t−(d+1)P | 1 |

The two extra samples differ by exactly fourteen ticks and reject
the entire terminal regime, including the transition where the
earlier proof of Ping no longer applies. Depth one alone gives
the onsets. Up to four consecutive ones can occur across a Duet
packet boundary, so the four tests also capture the other marks.

`Alto.exact` and `Alto.orderedReports` identify all alarm times.
`Alto.correct` and `Alto.converted` give the two reachability
equivalences. `Alto.allPairs`, `Alto.heads` and `Alto.growth` connect
the paired physical readings to the tag heads. On input 0001 the
first marked turn is 12, the first alarm is at 1799971, the last
break is at 1949111 and recurring alarms begin at 2098363.

## Interventions and scope

In separate diagnostic orbits flip either physical contact before
the last Queue turn. Every later selector and wait changes, including
those arbitrarily far into the stationary tail. Flipping both restores
the readings. The break date and all stationary launch dates stay
fixed. `Alto.response`, `Alto.changes` and `Alto.toggled` give these
claims for all later triples.

The growing source has a periodic stream of generated heads in this
regime. The stationary hardware retains one selector and supplies
that stream. This leaves open an unbounded physical queue with
arbitrary generated letters, and a first oscillator break caused
by a late unknown marked read. The last lag-14 break above signals
the handoff on both positive and negative runs.

For independent replay run
`python -m research compass_bell_crest_tempo_field_carry_alto 0001` or
`python -m research compass_bell_crest_tempo_field_carry_alto '' --edit 0 1 0`.
The default builds the exact initial cone for the three sensors.
Use `--full` to materialize the complete finite patch.
