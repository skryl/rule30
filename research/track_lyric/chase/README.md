# Five late listeners for the Copper Lyre orbit

One seven-cell photograph can certify an eight-rule source event. Read
sites −4 through 2 in increasing order. Report if the word is outside
this set.

```
1110110   1000101   0101101   1101001   0001111   0011000
0110101   0100101   1111101   1000001   0100011
```

The test works from tick zero and needs no clock or knowledge of the
input. [Chase.listeners](../../../Rule30/TrackLyricChaseResult.lean) proves
that for every word and every time a listener starts, there is a later
report, possibly immediately, exactly when a generated flag occurs in
the source. It gives the same guarantee separately for four other local
tests. Each test reads an ordinary orbit with no edits.

## Source, board and first reports

[Copper Lyre](../../../Rule30/CopperLyreResult.lean) uses these eight binary
cyclic tag appendants, with empty entries written ε.

```
ε   01101001   ε   00111110   ε   ε   ε   01101001
```

Each input 0 means the block 00111110, each 1 means 01000000.
The blocks evolve under eight consecutive binary commands apiece.
A low produces a low, a high produces a flag 01101001, and each
flag produces two flags. Thus the source predicate on this family
is simply that the supplied word contains a one. The physical board
is the unmodified `Lyre.bank pad w`, the first-high Drift installer
with `pad` leading zero letters. The short board uses twice the
length of w as padding. The long board uses `length × 2^length`.

Let j be the first one, numbered from zero. Put p = pad + j + 1,
T = 572p + 11 and D = 1194 + 1716p. These quantities describe the
answer. A listener can run without computing them.

| Lean detector | Test at each tick t | First completion |
| --- | --- | --- |
| `signal` | Sites t+577 through t+588 spell 000101101001 | T |
| `high` | A one at t + 582 − ((40t + 132) mod 572) | T |
| `flash` | The seven-cell photograph above | D |
| `monitor` | The pair at 1, 2 differs from the pair eleven ticks earlier | D |
| `report` | A zero at 1 if t mod 11 = 0, at −1 if the residue is 5, at 2 otherwise | D |

The first comparison for `monitor` starts at D−11. On a positive
input the quiet photograph at D would have been 0110101. Its final
bit changes and the first observed photograph outside the set is
**0110100**. No seven-cell report precedes the original two-tick
00 event at site 2. For the empty input or any all-zero word,
the entire board is the quiet background. All five tests stay silent.

[Chase.dates](../../../Rule30/TrackLyricChaseResult.lean) also links the short
board to the actual generated source block. For length n, the first
flag is at block index n+j. The next pass carries a flag at 2n+j
whose eight bits all match the orbit at time T starting at site T+581.
The straight twelve-bit detector includes that complete block. The
one-cell detector reads its second bit at T. These are block indices,
with eight binary commands in one block.

## Why a late listener still works

The arriving signal continues west. At D+9+26k its reference site
is a = −4−13k. [Chase.notch](../../../Rule30/TrackLyricChaseWave.lean) proves
that for either allowed profile, site a−3 changes from 1 to 0 in
eleven ticks. Rule 30 determines the left predecessor from the current
cell and the other two predecessors. Consequently an unchanged trace
at both sites 1 and 2 would force the western cell to be unchanged
as well. The discrepancy has to show up in the monitored pair.

The seven-bit [background words](../../../Rule30/TrackLyricChaseSnapshot.lean)
force a unique next quiet phase through their five interior cells.
A sustained run of quiet photographs therefore forbids that discrepancy.
For the [one-bit path](../../../Rule30/TrackLyricChaseNeedle.lean), five
consecutive ones force both sites 1 and 2 into their prescribed
phase. The resulting guarantees for a listener starting at D+u are

| Detector | Latest first completion after that start |
| --- | --- |
| `monitor`, `flash` | D + u + floor(u/2) + 52 |
| `report` | D + u + floor(u/2) + 56 |

These deadlines grow with the age of the signal. For the two detectors
near speed one, [Chase.reappear](../../../Rule30/TrackLyricChaseResult.lean)
gives a guaranteed subsequence at T + k × 572 × 4^(196+286(pad+n)).
That bound comes from periodicity along the sampled rays. Later captures
need not be fresh source events.

## Replay

```
python -m research track_lyric_chase 011
python -m research track_lyric_chase 000
python -m research track_lyric_chase 011 --long
python -m unittest discover -s tests -p 'test_track_lyric_chase.py'
```

On 011 the first moving report is at 4,587 and the first photograph
at 14,922. Through tick 17,150 the straight test sees five matches
at 4,587, 5,279, 8,033, 9,333 and 13,097. There are 2,037 photographs
outside the quiet set, 1,685 changes on the fixed pair and 1,115
zero readings on the bounded path. The longest measured gap between
photographs is ten ticks in this replay. All five counts are zero for
000. With long padding, 011 first reports at 14,883 and 45,810.

## Why the same tests fail on the universal Queue installation

[Chase.detectsWest](../../../Rule30/TrackLyricChaseFront.lean) characterizes
the bounded path against a silent reference. A zero at or after any
cutoff occurs exactly when some cell at or west of 2 differs from
the reference at or after that cutoff. A leftmost one moving steadily
west suffices. In particular `allQueue` proves that every standard
Queue installation triggers all three near-origin tests after every
cutoff C, by tick `2C + 27 + 2 × Queue.stamp`. The theorem
`repeatedFalse` instantiates this on a whole family of nonterminating
two-counter machines. Repeated listening alone cannot make these tests
sound there.

See [predetermined paths](../path/README.md) for further Queue
obstructions and the [010 Latch](../interval/README.md) for a
different eight-rule source and a periodic positive report.
