# A live command controls a returning letter

A generated [Reel](spindle_reel.md) Z marker starts a
[Forward](spindle_thread.md) gate sequence. While it runs, an
independent X letter keeps changing on the same eight right-moving
rays. The arriving register changes what that letter does on its last
turn. The resulting X byte drives a complete controller command and the
next write under the eight-rule tag program.

This connects a waiting register to a physical operation. It leaves
open how to turn the entire variable-length output back into a new
set of correctly aligned input lanes indefinitely.

## Run it

```sh
python -m research.track.spool.spindle_watch 00000 101
python -m research.track.spool.spindle_watch 00000 101 --edit 2
python -m research.track.spool.spindle_watch 01101 101 --depth 2 --resident 11000
python -m unittest tests.python.track.test_track_spool_spindle_watch
```

In the first two runs, the waiting letters all start at zero and turn
16 times. The live Z markers are sampled at tick 41. The second command
then flips **one site** in lane 2. The same gate stock executes on both
runs, and every earlier resident X reading agrees.

| Event | Ordinary run | Single-site diagnostic |
| --- | --- | --- |
| Generated Z before the edit | 00000 | 00000 |
| Resident visit 15, tick 1446 | 11111 | 11111 |
| Resident visit 16, tick 1542 | 00000 | 00000 |
| Arriving registers, tick 1620 | 00000 | 00100 |
| Combined X letters, tick 1638 | 00000 | 00100 |
| Letters after first thinning | 000 | 010 |
| Final command output | 0 | 101 |

The CLI also displays the following write in twelve-cell records. The
tests sample a single ordinary Rule 30 orbit with the AVX-512 runner
where available. They compare the tapes with independently executed
tag pops and include a scalar replay.

## Timing and coordinates

Use `k = --depth` and frame coordinate `r`. The physical site observed
at tick `t` is `r + t`. Position `J` is the western end of the combined
X byte in one lane. Define

```text
n = 4k + 3                Forward commands, then one final Hold
L = 16 + 13k              autonomous resident flips
T = 6 + 96(L + 1)         emission tick
W = 34 + 549 + 456(n+1)   frame displacement from drive to output
```

| Tick | Frame position | Physical content |
| --- | --- | --- |
| 0 | J + W | Independent drive X(b) |
| 6 + 96i, 0 ≤ i ≤ L | J | X(a XOR (i mod 2)) for the initial resident a |
| 41 | J + W − 60 | Single live site of the Z payload |
| 60 + 312(i + 1), 0 ≤ i ≤ n | J + W − 549 − 456i | Four-site register after i gates |
| T − 18 | J + 34 | Four-site register carrying the answer d |
| T | J | X(a XOR (L mod 2) XOR d) |

The CLI accepts one `--gates` string per lane. Its digits select
`0` Clear, `1` Flip, `2` Hold and `3` Set. The default sends the
drive unchanged through Holds and chooses the initial resident
`k mod 2`. In that specialization, each output is the drive bit.
Changing one drive bit changes just two adjacent sites in its initial
X byte. The gates are independent 456-site packets. An arbitrary
resident choice can also affect its own lane's western preimage.

## Why the arriving pulse matters

The terminal Hold supplies a period-12 boundary until the exact
arrival time. It has the same effect on the receiver for all
possible drive letters and gate programs of the chosen length.
With bit zero stored at J, the resident starts in the 34-cell word
`0x304877a9a` for zero or `0x304877a02` for one. At every visit its
whole block equals `0x3725ad000 + (128 >> current)`. The next
78 ticks prepare one of two contact words.

The final 18 ticks are a separate check. All four combinations of
resident and arrival, for all 64 possible remaining bits in the
light cone, emit the corresponding literal XOR byte. In particular,
arrival zero holds the last letter and arrival one flips it. The
western edge has the same history through this step in both cases.
That history lets the encoder install the remaining program in
advance without knowing the incoming result.

The inverse encoder uses the selected resident, depth and downstream
program. It contains no copy of the drive or its future answer.
The observer gathers marked X and Y slots and reads the phase as
in Reel. This observation is external. The proof supplies no
stationary detector equivalent to halting of the tag machine.

## Lean results

The files under `Rule30/` have prefix `TrackSpoolSpindleWatch`.

| Modules | Scope |
| --- | --- |
| [Watch](../../../Rule30/TrackSpoolSpindleWatch.lean), [Idle](../../../Rule30/TrackSpoolSpindleWatchIdle.lean), [Run](../../../Rule30/TrackSpoolSpindleWatchRun.lean) | Exact contact, every waiting turn, literal emission |
| [Pulse](../../../Rule30/TrackSpoolSpindleWatchPulse.lean), [Stock](../../../Rule30/TrackSpoolSpindleWatchStock.lean), [Board](../../../Rule30/TrackSpoolSpindleWatchBoard.lean), [Cause](../../../Rule30/TrackSpoolSpindleWatchCause.lean) | A generated Z feeds the gates, combines with a resident and preserves any specified western continuation |
| [Bank](../../../Rule30/TrackSpoolSpindleWatchBank.lean), [Source](../../../Rule30/TrackSpoolSpindleWatchSource.lean), [Input](../../../Rule30/TrackSpoolSpindleWatchInput.lean) | Separate physical lanes, two-site input edits, single-site generated interventions with all other lanes preserved |
| [Echo](../../../Rule30/TrackSpoolSpindleWatchEcho.lean), [Fixed](../../../Rule30/TrackSpoolSpindleWatchFixed.lean) | Complete padded controller command and next write for the actual eight-rule source |
| [Witness](../../../Rule30/TrackSpoolSpindleWatchWitness.lean) | `toggled` proves the five-lane change from [0] to P for every P and k, and `visits` exposes the resident at every return |

The equivalence to halting a two-counter program in `fixedInput` is a
property of the mathematical source. The physical Rule 30 side of that
theorem covers the specified finite prefix only.

## Further operations in the same run

A nonempty finite sequence of waiting registers and gate panels can
repeat forever on an ultimately periodic western background.
[Chain](../../../Rule30/TrackSpoolSpindleWatchChain.lean) composes unequal
stages and [Periodic](../../../Rule30/TrackSpoolSpindleWatchPeriodic.lean)
restores the controller without a reload. Each stage consumes the
generated X byte from its predecessor.
[Again](../../../Rule30/TrackSpoolSpindleWatchAgain.lean) proves that
editing a generated marker still gives the specified future on that
same program. These stages retain one bit between visits.

A [two-bit variant](spindle_watch_four.md) instead keeps both operands
at contact. An autonomous cycle makes two literal cells control one
another, and a general compiler implements any function on the four states.
