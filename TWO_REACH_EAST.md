# East of the five-state controller

The moving packet has a protected western half-line. The eastern
side can hold arbitrarily much information while the packet remains
in a fixed finite state. The main import is
`Rule30.TwoReachEastPayload`. The namespace is
`Rule30.Two.Reach.East`.

## A natural-number clock

Take the rotation-only left stock from
[the dwell construction](TWO_REACH_DWELL.md). A turn lasts 13 Rule 30
ticks and shifts the origin six sites west. A cycle lasts 15 turns,
or five low command slots. Starting with `seed`, set

    counter n = frame seed (15*n).

The initial row is periodic on the left with a short seam, contains a
537-cell word at sites 0 through 536, and is blank to the right.
`encoded` and `geometry` give the exact finite input for any n with
start −12418 and length 12418 + 537 + 285n. The Python constructor
`two_reach_east.counter` uses packed local-rule updates to build it.
Preparation costs grow with n.

`advance` proves that another k cycles gives precisely the complete
row for n+k in the new frame. At each cycle boundary, the following
readings are relative to that boundary's origin.

| Raw tick | Site | Meaning at magnitude n |
| --- | --- | --- |
| 0 | +212 | low bit |
| 0 | +529 | second bit |
| 0 | +510 | n divisible by four |
| 1 | +547 | n positive |
| 9 | +536 | n zero |

The first three are immediate instances of `flag`. All 16 Boolean
functions of the two low bits have single-site representatives.
The last two use a different fact. After one complete cycle, any
of the four valid prefixes, with any right exterior, forces the
positive readings. A direct 19-cell cone verifies the zero response
on the blank extension of the seed. This is a test of the entire
natural number along the increment orbit. The tested zero does not
return once the counter has advanced.

For any p > 0, `differs` separates n and n+p by a site in

    [212, 2^(390p) + 285p).

This is independent of n. It also separates arbitrarily aged copies.
The much stronger quantification in `Stock.separates` applies to any
east extension of either of two western stocks, in individual turns.
If a positive lag p in turns left the first 2^(26p) + 19p east cells
unchanged, two equal 26p-bit spatial windows would occur. Rule 30
left permutivity propagates that equality backwards through the whole
western half. The nonperiodic seam rules out such a pure spatial
period. `Stock.read` and `recover` give bounded-search readers with a
known reference row and elapsed time. The worst-case width is large.
`Stock.no_summary` rules out a fixed d-label summary for all these
growing observations.

## A persistent two-bit write

`Dial.Ready` requires only the left stock and a 537-cell word. Given
a ready phase q, replacing physical site +509 by c and running for
390 ticks rejoins the same family with phase `update q c + 2` modulo
four. At 780 ticks the normalized phase has the same low bit and its
high bit is cleared precisely when c and the low bit are both high.
The entire right exterior is free. The four-phase invariant can be
used again after each such write.

The intervention admits a raw inward sensitivity test. Compare the
two rows written with c = 0 and c = 1. At every time 390 + 195k,
their site 505 − (180 + 90k) differs exactly when q = 3. Thus
`Dial.Ready.sensitivity` reads the same stored intervention four
sites closer to the moving guard after an arbitrarily long delay.
`Shield.hidden` proves that every relative site through +8 is
unchanged between these two runs at every tick. The control is an
external single-cell intervention. Only the two-bit phase has a
specified update under this write.

## Autonomous serial archive

Given an ordinary five-state run starting at the origin, let n
commands execute and wait any additional t ticks. At T = 39n + t,
sample exactly n sites

    T − 1 − 57j,     j = 0, ..., n−1.

At t = 0 these are sites 56, 113, …, 57n−1 in the new frame, ordered
from farthest east back toward the packet. `Archive.restore` recovers
the complete issued command list from those bits and the known
initial nonnegative half-row. No information about the unread
command tail is needed. In particular there is a 1-to-1 archive even
if two runs have the same finite packet at the end.

At the beginning of a slot, the current raw command occupies −1.
The rightmost ray from that site carries the command XOR a correction
determined by the initial east side alone. Recover the command, then
update the known east side using the 57 protected inputs of that
slot. Repeat for the suffix. `Archive.same` and `Archive.program`
also give the inverse direction. Any n desired raw output bits at
these sites are attainable using that same triangular algorithm.

`Archive.simultaneous` adds a payload prefix of n+5 slots before an
arbitrary program. The first n slots program the archive and five
more select the desired start state for the real program. Only the
program length enters this prefix. At the unique candidate alarm tick
the archive sites simultaneously hold the chosen n bits. At every
tick the existing stationary detector fires exactly at its prescribed
date when the subsequent program reaches state zero. All n output
sites lie strictly east of its 137-cell alarm window. Payload synthesis
uses finite light-cone computation for a known read date. The
full-history decoder is external and the archive exits to the east.

These are increment, storage, program and separation results. A
reusable decrement of the unbounded clock and a return path from
the unbounded archive into the protected packet remain open. The
finite interface obstruction in [the monitor note](TWO_REACH_MONITOR.md)
still applies to the guarded observation area.

## Reproduction

Run `lake build Rule30.TwoReachEastPayload` and
`python3 -m unittest discover -s tests -p test_two_reach_east.py`.
The tests regenerate the four words from a short low-command orbit,
recompute all 20 one- and three-tick step certificates, check direct
light cones with and without interventions, exercise archive
bijections, and vary the real program independently of the storage
prefix. The alarm replay uses the compact verified guard. Lean proves
the uniform guard version and the simultaneous observation theorem.
