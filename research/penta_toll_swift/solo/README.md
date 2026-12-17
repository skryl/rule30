# A direct two-bit return on the open Swift receiver

Each input bit occupies one physical cell. For all four choices, the
first four equally spaced observations of **site 220** are A, B, A, B.
These are finite raw Rule 30 measurements, with an explicit failure on
the next observation when A is zero. The controller and the links from
a finite table to the original orbit, queue and causal paths are proved
in Lean. The measured tables remain hypotheses of the corresponding
Lean theorems.

## One turn at a time

The [longer receivers](../loop/README.md) hold a bit for three
slots. [Solo](../../../Rule30/PentaTollSwiftBootSolo.lean) uses one open burst
per turn to test the return itself. Set P = 69537. Take time Pj as the
start of turn j, including j = 0. For any finite eastern word on a zero
background, [Profile.signals](../../../Rule30/PentaTollSwiftBootSoloOrbit.lean)
proves the following observations on every turn.

| Offset | Site | Reading |
| --- | --- | --- |
| 0 | 220 | The new bit |
| 344 | 4 | The same bit |
| 344 | 5 | Zero |
| 349, 352 | −1 | The same bit twice |

The destination table has four entries indexed by the phase and
the bit. Its first two entries are zero. This keeps the phase low.
The other two entries affect the initial western supply even though
the controller never visits their addresses. The supply is fixed
before the run, independent of both operands and all future pickups.
At **every** turn start the entire row strictly west of site 220 is
the same across inputs and turn indices. The stronger closure statement
`Profile.closed` allows any eastern half-row. The western supply has a
computable finite prefix for every bounded experiment.

The depth-d [queue](../../../Rule30/PentaTollSwiftBootSoloFIFO.lean) starts
with the first d raw pickups. Each turn removes the head and appends
the site −1 lamp at offset 349. An attachment through n returns means
that for 0 ≤ j < n the lamp of turn j equals the pickup of turn d+j.
`Attached.fifo` proves the queue has length d and its head is the
actual pickup after each of these operations. The lamp occurs strictly
between its source and destination pickups for d > 0. This tests both
zero and one entries. It places no external writer on the orbit.

## Two independent physical input sites

Use the profile with destination table (0, 0, 3, 1). Install A at 220
and B at 237. The common high sites east of 220 are
221, 222, 223, 225, 228, 229, 230 and 231.
All other sites east of 220 start low.

| A | B | Site 220 at turns 0 through 8 | Matching consecutive returns |
| --- | --- | --- | --- |
| 0 | 0 | 000011010 | 2 |
| 0 | 1 | 010111011 | 2 |
| 1 | 0 | 101011011 | 3 |
| 1 | 1 | 111111111 | 7 |

[Direct.Test](../../../Rule30/PentaTollSwiftBootSoloDirect.lean) records only
the three later observations at turns 1, 2 and 3 for each input.
`Test.rotate` proves the successive queues are [A,B], [B,A] and
[A,B]. In particular the raw lamp at tick 349 returns at tick 139074,
and the lamp at tick 69886 returns at tick 208611. `Direct.Next`
states the four turn-4 observations. On this additional premise
`Test.third` proves that the third return succeeds exactly for A = 1.

Each input bit can be varied alone. With B fixed, at turn 1 both
rows agree through 220, including the pickup B. Yet turn 2 differs
at 220. With A fixed, the same argument applies to turns 2 and 3.
[Direct.Test.aPath and bPath](../../../Rule30/PentaTollSwiftBootSoloRoute.lean)
trace each difference back to its unique initial site through a site
in [221, 69757] at the intervening turn. These are chains of differing
physical cells on the two original orbits. They force storage east of
the pickup. They do not imply that the lamp itself is the unique
causal source of the later bit.

A second encoding uses the complement of B at 233 and common highs
at 221, 222, 223, 227, 230, 231, 234, 236, 238, 239, 240, 241 and
244. With the same western supply its traces in table order are
000011111, 010111101, 101011011 and 111111110. It also ends the
first four turns with both bits returned. Its last input fails the
seventh comparison, which still succeeds in the main table.

## A third physical marker

Keep the direct installation above. A high at 25440 supplies C in
the merge experiment. Move that site to 25680 in the insertion
experiment. All other cells are unchanged. Both placements give at
least two complete copies of the following word at site 220.

* Merge gives [A, B OR C].
* Insertion gives [A,1,1] if B and C are both high. It otherwise
  gives [A, B OR C].

| A,B | C = 0, either position | C = 1 at 25440 | C = 1 at 25680 |
| --- | --- | --- | --- |
| 0,0 | 000011 | 010111 | 010111 |
| 0,1 | 010111 | 010110 | 011011 |
| 1,0 | 101011 | 111111 | 111101 |
| 1,1 | 111111 | 111111 | 111111 |

[Select.Test.rotate](../../../Rule30/PentaTollSwiftBootSoloSelect.lean)
proves the rotation under the six-turn table. With B low, C
can be detected at turn 1. No measurement confined to initial
sites strictly west of C can predict this pickup in both rows.
`Test.trail` gives the intervening path of differences.

[Select.Test.firstLamp](../../../Rule30/PentaTollSwiftBootSoloSelectLamp.lean)
gives OR and NOR at site 4 at ticks 69881 and 69882 and again at
site −3 nine ticks later. A small corollary is a half-adder. In
the insertion placement with A low, `Test.half` gives the carry at
site −1 at tick 139423 and the sum bit there at 208960.

A shorter alternative takes common highs at 221 and 228 and places
B and C at 233 and 267. Each adds one high to the end of [A]. The
seven-turn measurements in order ABC = 000 through 111 are
0001101, 0101110, 0101011, 0110111, 1111111, 1111010, 1111111 and
1111111. Each includes two copies of [A] followed within each
copy by B+C ones.

[Growing and shrinking words](../grow/README.md) use the
same open turns with variable-length emissions. They give physical
tests of repeated unary increments, two simultaneous counters and
a zero report on a complete countdown.

## Three complete rotations with the second bit fixed

The standard profile has destination table (0, 0, 4, 4). A scan
exhausts the 256 common words on sites 221 through 228, bit 0 at
221. Each word must work for both A values with the same second
pickup B and must continue returning the corresponding lamps.

| Successful returns required | Words with B = 0 | Words with B = 1 |
| --- | --- | --- |
| 1 | 2 | 33 |
| 2 | 0 | 18 |
| 3 | 0 | 3 |
| 4, 5 or 6 | 0 | 2 |
| 7 | 0 | 0 |

The two B = 0 words are 77 and 205. With three returns the surviving
B = 1 words are 79, 132 and 207. Only 79 and 207 reach six.
[Survey.classify](../../../Rule30/PentaTollSwiftBootSoloReport.lean) uses the
finite six- and seven-return tests to classify every horizon of at
least six. `Survey.rotations` gives three complete rotations of [A,1].
For word 79 the eleven pickups through turn 10 are 01010101111 and
11111111110. The long run of ones also ends.

## A smaller input with timed contacts

On the standard profile use A at 220, highs at 223 and 227, and the
complement of B at both 221 and 224. The first four raw pickups at
220 are A, B, A, ¬B. A clock with period four turns samples site 4
at offset 344 and site −3 nine ticks later. On turns congruent to 3
modulo 4, both samples are one tick later. [Solo.actual](../../../Rule30/PentaTollSwiftBootSoloClock.lean)
proves that the two raw readings agree and that the extra tick
complements the pickup for every turn. The schedule depends only on
time. With the four measured starts,
[Table.rotate](../../../Rule30/PentaTollSwiftBootSoloPair.lean) therefore gives
A, B, A, B at these two fixed contacts without a Boolean operation by
the observer.

## Why repeating contacts do not give a periodic memory state

[Attach.unique](../../../Rule30/PentaTollSwiftBootEastUnique.lean) proves that
two globally time-periodic Rule 30 rows agreeing on a western
half-line coincide. For a closed receiver any repetition of an
entire eastern state therefore implies that the state is fixed from
that turn on. This argument allows an arbitrary infinite eastern
input.

For finite words on a zero background
[Attach.Closed.never](../../../Rule30/PentaTollSwiftBootEastMemory.lean)
rules out even that case. A rightmost high exists and moves one site
east per tick. The same argument with differences shows that distinct
eventually equal eastern words remain distinguishable under every
iteration. A periodic local trace remains possible in principle.
The unbounded ordered return required by
[the two-counter construction](../boot/README.md) is open.

## Replay

Build `orbit_fast` and `preload_fast` first. Each replay checks the
site-220 sequence, 564 cells immediately to its west at every turn,
the eight-cell packet at offset 344 and both lamps on each completed
turn. The timed variant also checks both polarities at sites 4 and −3.

```sh
python3 -B -m research penta_toll_swift_boot_solo --direct --turns 8
python3 -B -m research penta_toll_swift_boot_solo --inverted --turns 8
python3 -B -m research penta_toll_swift_boot_solo --marks --turns 5
python3 -B -m research penta_toll_swift_boot_solo --unary --turns 6
python3 -B -m research penta_toll_swift_boot_solo --pair --turns 6
python3 -B -m research penta_toll_swift_boot_solo --scan 8 --turns 8
python3 -B -m research penta_toll_swift_boot_solo 221 222 223 224 227 --turns 10
PYTHONPATH=.:tests python3 -B -m unittest test_penta_toll_swift_boot.SoloRawTests -v
```
