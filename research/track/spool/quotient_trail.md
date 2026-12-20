# Three conditional writes and their first use

[Lean theorem](../../../Rule30/TrackSpoolQuotientDelayTrailSource.lean) ·
[Two-slot predecessor](quotient_ink.md) ·
[Alternative timing representation](quotient_charge.md)

A single finite initial row generates three append requests and places
their compacted result in three blank cells. An independent fourth
letter is visible when the writes finish. On the following tick, its
cell flips if at least one request was made. The rest of the word can
be arbitrarily long. No external changes are needed during the run.

The source table here has five entries, each of length one. Its queue
can only shrink or stay the same length. **This example cannot supply
universal computation.** It tests physical operations we would also
need for a more powerful program. It is separate from five-rule Bobbin.

## The source program

At each step, remove the leading bit. If it is 1, append the current
command. Advance to the next command even when the removed bit is 0.

| Phase | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| Appendant | 1 | 0 | 1 | 1 | 1 |

Choose four bits `a b c d` followed by a finite string `w`. To generate
this queue at phase 2, start at phase 0 with `a !a`, followed by
`0 0 0 x !x` for every subsequent bit x, including b, c and d.
For each pair, the first two phases together write just x. Each triple
of zeros skips phases 2, 3 and 4. A sweep consumes every original input
bit. The next three commands consume a, b, c and return to phase 0.

Each free source letter is one binary choice in a weighted bank. The
compiler uses the paired representation directly. It does not run an
arbitrary source program to obtain a new input. The four leading weights
are 1, 332, 282 and 512. Each later weight and the alignment padding
depend only on position and length. The initial row has zeros outside
a finite interval. The proved spacing grows as a tower of exponentials,
so this general construction is a mathematical existence result.

## Watching one orbit

At tick t, ray j means physical site t + j. Let T be the first tick
when rays 0 through 7 display `00001001`, the low bits first of 0x90.
This window identifies every contact. Its occurrence conveys no halt
information.

| Ray | T | T + 19 | T + 20 |
| --- | --- | --- | --- |
| +8 | a | | |
| −13 | b | | |
| −12 | c | | |
| −19 | 0 | at least one request | |
| −17 | 0 | at least two requests | |
| −15 | 0 | all three requests | |
| −21 | b XOR c XOR d | d | d XOR (a OR b OR c) |
| Suffix rays | w | w | w |

A blank entry means the claim does not constrain that cell. For example,
for `a b c d = 1 0 1 0` and `w = 01`, the output slots at T + 19
read `110`. The observer reads the new queue as `0 01 11`, at phase 0.
At T + 20 ray −21 is 1.

The [receiver](../../../Rule30/LampStopOctaveRankNext.lean) proves the
last operation directly. At T + 19 the neighbors of ray −21 are
`a OR (b AND c)` and `a OR b OR c`. Their OR is the first written
slot. Rule 30 in these coordinates computes the old bit XOR that OR.
A diagnostic change to ray +8 at T replaces a in the entire calculation,
even with all surrounding cells fixed. Changing b or c in the input
bank can affect other cells too. The theorem does not claim independent
one-cell edits for those two heads.

## Reading an arbitrary suffix in order

On a ray j, a bit holds while the next two cells to its east are zero.
If the nearest eastern 1 is exactly D places away, the gap shrinks by
two per tick. The first flip occurs after exactly ⌈D/2⌉ ticks.
[Gap.event](../../../Rule30/TrackSpoolQuotientDelayTrail.lean) proves
this from the local rule without assuming anything past that 1.

The [receiver construction](../../../Rule30/TrackSpoolQuotientDelayTrailPanel.lean)
starts with a 21-cell panel and a single 1 immediately west of it.
Number the western cells from 0 at ray −1. At the contact for a small
charge m, the westernmost 1 has index `21 + 292 + 136m`. A higher
charge of 2 to the power e has a first site that changes. All lower
sites ignore it and all higher powers. Choosing these exponents far
enough apart puts each letter in a cell beyond the preceding western
edge, where the old value was zero.

For the first suffix bit, m equals `166b + 141c + 256d`. Later m
also includes all earlier suffix charges. At each new position, the
distance to that preceding edge gives the exact time of the first
flip. The [spacing proof](../../../Rule30/TrackSpoolQuotientDelayTrailRead.lean)
orders all these dates and reserves at least 20 ticks for the three
writes. A 1 advances the next date by 68 times its charge compared with
a 0 in that position.

This dependence on earlier charges has a precise limitation.
[Format.shield](../../../Rule30/TrackSpoolQuotientDelayTrailKeep.lean)
proves that changing any one cell in the panel or farther east at T
leaves the entire sequence of suffix first flips intact. The pulses
that determine those flips are already present. To deliver new
instructions to the suffix we need another interaction.

## What the reader still supplies

Given the suffix length and the locations of its cells, the reader
takes d and the suffix, then the leading run of ones in the three
output slots. It can do this from one row 19 ticks after the marker,
without the input bits or the numerical value of T. The cells have yet
to turn this distributed representation into the next complete
instruction interface. The immediate flip at T + 20 is a use of the
written result. It does not by itself implement phase 0.
