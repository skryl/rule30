# Return from storage to an active writer

A bit stored beyond site 84 sets the phase of a new writer at
site 0. This writer can accept any finite continuation. A single
site-85 edit reverses the resumed phase and selects the opposite
branch for **every** continuation. One Rule 30 row contains the
initial choice, the fixed return mechanism and the raw continuation.
The clock at site 0 misses its first odd beat exactly on the first
marked issue. Both edits described below are tests on copies.

## One source and one physical run

Use the [Seam](../seam/README.md) cyclic tag program
`(01, 11, 00, 0001)`. For a bit b and arbitrary word w, start at
phase zero and expand each letter c of the following string to
c010. Append the raw sentinel 1000.

```
0^11 b 0^51 w
```

Each group produces an optional 01 if c is high, then a compulsory
00. The sentinel produces a final 01. The signal convention in
this construction is an **issue of 11** on the second sweep.
Unmarked live executions keep issuing 0001. The empty-tape test
in [Recall](../recall/README.md) uses a different source ending.

At physical tick 225, flipping just site 1 gives the entire future
for the opposite b, with w unchanged. At tick 240 the station
displays 0001 on b=1 and 0010 on b=0. These represent a real write
and a vacancy respectively. The corresponding tag command is
279+4|w|, counting from zero. After the first 63 groups, the
remaining second-sweep queue is the train of w, including its
final 01, followed by exactly b copies of 0001.

The first 63 frames take 1260 ticks. After 208 additional high
inputs both versions agree through site 84, including all sites
to the west. Site 85 differs. For 290 ticks a fixed common
sequence of inputs brings the phase back to the station. At tick
1758 the low 13 bits starting at site 1 are as follows.

| b | Ordinary run | Flip site 85 at tick 1468 |
| --- | ---: | ---: |
| 0 | 1188 | 3690 |
| 1 | 3690 | 1188 |

These are opposite admitted writer states. The next raw group
is taken directly from w, or the sentinel if w is empty. Each
further contact has sites 0, 1, 2 equal to the next input, zero
and the current phase bit. A vacancy consumes only its 00 pair.
For a populated slot the incoming 01 issues 0001 at phase two or
11 at phase zero. New writes go behind the unread records. An
arbitrary number of these transitions occurs without reinstallation.

The clock is continuous. A first mark at suffix group i, starting
at zero, yields two consecutive lows at site 0 beginning at
1778+20i. The marked 11 appears at sites 3 and 4. Every earlier
odd tick was high. Without a mark every odd tick stays high
forever. The two consecutive lows can be detected without a group
index or a supplied date. During the comparison the spatial pair
01 at sites 0 and 1 alone is unsuitable as a detector.

## Installation and scope

Two fixed masks encode the 145 even commands and their site-1
conditions, low bit first. Each is followed by a high tick.

```
0x1530f363ddc19955fa15a2e182059c6bd9f8a
0x114f10000204030008002081123820038040
```

For a low command, the second mask specifies the required
neighbor. The first 128 pairs came from the [Probe](../probe/README.md)
diagonal until its final low. The remaining 17 pairs were found
by searching for a common return to opposite admitted phases.
The same masks work on both ordinary and both edited rows.
The western patch length is 31·879+310(|w|+1), with the usual
155-periodic tail. The east starts at 106 followed by zeros.

The design uses a particular prepared pair of possible storage
states. All later raw inputs are free and the physical stored
phase controls the next writer. This proves one return across a
cleared region. It leaves open repeated arbitrary storage returns
and general cyclic tag simulation.

## Checks

Import [ForwardLoomRejoinExample](../../../Rule30/ForwardLoomRejoinExample.lean)
for the Lean results in `Rule30.ForwardLoom.Rejoin`. Main
declarations include `installed`, `placed`, `together`, `handoff`,
`exact`, `opposite`, `Trail.vacant`, `Trail.writes`, `seriesAlarm`
and `seriesWrites`. The raw replay uses ordinary Rule 30 and an
independent tag execution. For the test below, b=0 produces four
further ordinary writes and no mark. With b=1, command 421 issues
11 and the first double low begins at tick 1858.

```sh
python -m research forward_loom_rejoin 0000111
python -m unittest discover -s tests -p test_forward_loom_rejoin.py
```
