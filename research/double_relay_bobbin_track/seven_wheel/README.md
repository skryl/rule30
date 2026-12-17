# Two highs on one stationary column

An eight-rule cyclic tag interpreter produces a pair of distinctive
highs. A stationary Rule 30 register recognizes the pair with a single
input column and announces a match forever. The [source](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeScript.lean)
and [receiver](../../../Rule30/DoubleRelayBobbinTrackSevenWheelPair.lean) are
verified separately. **Transmission remains open.** The machine
theorem requires an exact stream while the receiver is listening.

## Two consecutive turns of one real orbit

Start the register in checkpoint 0. Program the western control to
recognize the ordered pair of residues **0, 4 modulo 7**. Keep every
initial cell except x = 40 fixed. The following are raw Rule 30 reads,
including the second decision and the alarm. Nothing is changed after
startup. There is no externally supplied second bit.

| Turn | Tick of first read | Phase | Site 17 pair if x = 40 was 1 | Pair if x = 40 was 0 |
|---:|---:|---:|---|---|
| 0 | 13,577 | 0 | 11 | 01 |
| 1 | 1,062,153 | 4 | 11 | 01 |
| 2 | 2,110,729 | 1 | 00 | 01 |

The first bit is data. The next tick at the same site indicates
whether the circuit is still listening. The high seed goes through
checkpoints 0, 1, 3. The first alarm begins at **2,112,831** and the
verified schedule repeats every 1,048,576 ticks. The low seed stays
in checkpoint 0 through both decisions. It is silent through the
third alarm check. We make no claim of perpetual silence on that seed.

The finite replay builds the needed part of the western program and
uses the [Diagonal](../../forward_loom/b75_diagonal/README.md) label 5 at the
origin. Sites 33–44 contain 535 or 663, low bit first. Sites between
the label and that patch and sites farther east are blank. The raw
test checks the three register labels, contacts, returned words,
input column, two bridges and three 379-probe alarm windows. The
[turn theorem](../../../Rule30/DoubleRelayBobbinTrackSevenWheelTurns.lean)
excludes all earlier starts on an installed receiver and gives the
entire schedule whenever its first two bits are high. The raw cone
test demonstrates the prefix for this pair of seeds.

## A pair criterion for the interpreter

[Edge.Script](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeScript.lean) adds
a marker bank and [Duo](../latch_duo/README.md)
changes the lengths of the silent stretches around the highs.
The bank excludes a spurious pair on live executions. The final
table has eight appendants with 206,161,576,048 bits in total.
The phase test is uniform in the simulated program and its input.

Check **consecutive highs**. Lows between them are allowed. A high
at the first phase leaves the receiver waiting for the second.
A high at the second phase completes the match if it was waiting.
Any other high resets progress. After a match all bits are ignored.

| Source | High phases | Direct delivery date for a read at t | Alternate date for the common 0,4 receiver |
|---|---|---|---|
| Prepared Queue | 1, 6 | t | 5t + 4,194,304 |
| Literal input | 4, 0 | t + 2,097,151 | 6t + 6,291,450 |

Every delivery date is a multiple of 1,048,576. The alternate maps
are strictly increasing. Each sends its two required residues to
0 and 4, and no other residues map there. The
[clock proof](../../../Rule30/DoubleRelayBobbinTrackSevenWheelDuo.lean)
checks both directions. In direct mode the [Courier](../../track_chime/courier/README.md)
cost of 73,400,320 ticks per site adds ten whole rounds. Any
nondecreasing hop counts work. This timing calculation does not
construct a series of physical launches.

On either installation, a sender must make x = 17 at 13,577 ticks
into each listening turn equal to the presence of a delivered high
at the turn's start. This includes every silent turn. With that
assumption, [dualScript and directScript](../../../Rule30/DoubleRelayBobbinTrackSevenWheelScript.lean)
identify both the existence and the indefinite repetition of alarms
at x = −884 with two-counter halting. These are conditional statements
for arbitrary programs. The two-turn example tests the receiver alone.

### Regression inputs

For payload `001`, eleven zero bits give the first confirming high
at index 47 counting from zero. Changing the final input bit to one
gives a live cycle. Dropping a single intervening high can create a
false positive on a live input. The marker condition and the order
and completeness of the delivered events matter.

The same seven-turn platform also handles the earlier
[three-high test](../seven/README.md) on one column.
[Wheel.fixed](../../../Rule30/DoubleRelayBobbinTrackSevenWheelLink.lean)
uses delay zero on the prepared orbit and 2,097,151 ticks on the
literal orbit.

```sh
lake build Rule30.DoubleRelayBobbinTrackSevenWheelScript
python3 -m research double_relay_bobbin_track_seven_wheel --literal --shared
make orbit_fast preload_fast
python3 -m research double_relay_bobbin_track_seven_wheel --raw
TRACK_WHEEL_FULL=1 python3 -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_seven_wheel
```
