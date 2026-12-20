# Reusing a written slot in a fourth tag command

[Source proof](../../../Rule30/TrackSpoolQuotientDelayTrailPairSource.lean) ·
[Physical gate](../../../Rule30/TrackSpoolQuotientDelayTrailPairGate.lean) ·
[Replay](quotient_pair.py)

Use the [five-command example](quotient_trail.md) on the generated
queue `0 b 0 d w`. The two free bits b and d are independent and w
is any finite word. After the first three commands the new queue is
`d w` followed by b copies of 1. Command 0 then consumes d and writes
one more 1 when d is high. We can now observe the next queue in a
single row. There is also a two-date test for how the newly written
slot affects the computation.

| b | d | After three commands | After four | Binary count, low bit first |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 w | w | 00 |
| 0 | 1 | 1 w | w 1 | 10 |
| 1 | 0 | 0 w 1 | w 1 | 10 |
| 1 | 1 | 1 w 1 | w 1 1 | 01 |

The fourth command cannot increase the total queue length. The table
with five one-letter appendants is a test of reuse, separate from the
five-rule Bobbin compiler and the universal eight-rule program.

## Two observations of the same run

Ray j at tick t means site t + j. Let T be the first appearance of
the byte 0x90 on rays 0 through 7. Put S = T + 19.

* At T, ray −13 is b and the slot at −19 is blank.
* At S, ray −19 holds the written b and ray −21 is the next head d.
  Ray −20 is clear.
* At S + 1, ray −21 is b XOR d.
* At S + 8, ray −32 gives b XOR d and each of −31 to −28 holds
  b AND d. The two adjacent bits at −32 and −31 give b + d in binary.
* At S + 10, ray −32 gives b OR d.

The suffix w is unchanged on its own rays throughout. To read the
queue after four commands, take w and append the number of ones given
by the binary count at S + 8. The new phase is 1. The observer knows
the suffix length and layout. The circuit has yet to assemble those
pieces into another working input.

**Causality test.** At S set only rays −19 and −21 to h and g. Leave
all other cells as they were. For every original b,d and every h,g,
the observations at S + 1 and S + 10 become h XOR g and h OR g.
These two values suffice to recover the new number of ones. A low
OR means zero, a high XOR means one, and a high OR with low XOR means
two. The same intervened row has the same suffix. These claims cover
all 16 cases. The single-row sum at S + 8 is proved only for ordinary
runs. Other copies of the operands can still affect that reading.

The general board uses two fields of weights 1356 and 7680 followed
by the protected suffix and alignment fields. The receiver is 32
cells wide and repeats after 4096 periods of 68 ticks. The effective
phase is 678b + 3840d modulo 4096. This suffices for the gate because
the [clock proof](../../../Rule30/TrackSpoolQuotientDelayTrailPairCheck.lean)
covers every period. A search over western continuations and independent
interventions produced the receiver `0xf74f85fc`.

## Replaying the proof

The default tool evolves the exact 59 cells at contact. The longer
run uses an alternative compact installation with an empty suffix.
It uses a weight of 512 controlled by d instead of 7680 controlled
by its complement. This contributes 256(1 − d) to the quotient.
The receiver starts 725 periods into its cycle, the same on all inputs.
Its fixed initial charge is 130091. Since 725 + 130091 + 256 is
divisible by 4096, the effective phase agrees for every b,d. The longer
run is a numerical check of that compact variant.

```sh
python3 -m research.track.spool.quotient_pair
python3 -m research.track.spool.quotient_pair --override 10
python3 -m unittest tests.python.track.test_track_spool_quotient_pair
make orbit_fast
python3 -m research.track.spool.quotient_pair --whole
```

The last command evolves four boards of more than 11 million cells.
Each output line gives b, d, the runner, T and eight samples in order.
The first two are the empty slot and b at T. Next come d and b at S
before any edits, parity at S + 1, both count bits at S + 8, then OR
at S + 10.

All four full-board replays of the compact variant matched the eight
predicted samples on the AVX-512 runner.

| b | d | T | Samples in time order |
| --- | --- | --- | --- |
| 0 | 0 | 8,863,742 | `00000000` |
| 0 | 1 | 8,846,334 | `00101101` |
| 1 | 0 | 8,909,846 | `01011101` |
| 1 | 1 | 8,892,438 | `01110011` |
