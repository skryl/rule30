# A fixed stop word on the infinite head stream

The [true-head experiment](../head/README.md) can run forever.
Use the same six appendants and input family, with original length L.
The ordinary Rule 30 bit at site 1184 and tick 69,537k + 66,987 is
the actual source head on every turn k. This includes every later
return of a generated one.

**A single fixed word at site −850 tests for halting.** Its only starts
are at ticks 69,537k + 965 where k = L + 9 + 6j for some j ≥ 0 and
the source queue is empty. It takes at most nine more turns after the
queue empties to reach such a start. The reader can scan without L,
a clock phase, the input digits or any record of previous deletions.

| Test | Start | Length |
| --- | --- | ---: |
| Temporal, samples at −850 | Any candidate tick | 67,719 |
| Spatial, one row at any candidate tick | Site −68,568 | 68,086 |

Both words are extracted at local tick 965 for incoming label 4 and
command 9. This is a constant reference independent of the input.
The spatial test fires exactly at the temporal starts. The shorter
Holly alarm on its own would fire prematurely on input 000 with
older data still waiting.

## Distinguishing the command in progress

[Scope.table and Scope.identifies](../../../Rule30/TagRelayScope.lean) apply to
**any** checked 792-command Radix controller. At tick 965 the cells
from −68,568 through −52,968 determine the entire next-label map.
Equivalently, use the 15,601 samples at −850 from tick 53,083 through
68,683. The proof compares any two incoming labels, any prior histories
and any future decks, including unrelated controls.

To see why, install the same test label on both sides of the comparison.
The western strip is unaffected, and the eastern part of the reference
row at tick 965 is then fixed. Left permutivity lets the sensor samples
recover the strip from that eastern boundary. Its forward cone contains
the sites that encode the next register for every test label. It also
contains the test pin at 1184. This last fact separates the two old
digit instructions even though both act as the identity.

[Stream.distinguish and Stream.history](../../../Rule30/TagRelayHeadStreamRead.lean)
prove that these sensor blocks identify each of the fifteen instructions
and recover the entire older word through the first generated turn.
The reader knows the turn boundaries for this reconstruction. The two
old instructions are 13 and 14, rotation is 12, and the remaining twelve
are the transient and recurring generated phases.

Command 9 is singled out by sending input label 0 to 2. The long stop
word contains both the regular Holly test of incoming label 4 and the
command signature. [Scope.spatial_iff and Scope.temporal_iff](../../../Rule30/TagRelayScopeDetector.lean)
combine these, ruling out every false start between turns.

## Orbit, intervention and scope

[Stream.family](../../../Rule30/TagRelayHeadStreamAlarm.lean) gives a Lean
simulation on these cyclic tag inputs. The [controller](../../../Rule30/TagRelayHeadStream.lean)
is six-periodic after L + 8 turns. For each fixed older word there is
one pair of periodic exteriors for all eight initial triples. The
western period can depend on that older word. This is a different
guarantee from the finite experiment with one common period-101
background for all inputs and time limits.

An [initial intervention](../../../Rule30/TagRelayHeadStreamFeedback.lean) can
replace any one of the first three admissions at its physical contact.
On either live input 001 or 111, change the high pin at any turn
k = L + 8 + 3j to low. This cancels an entire new 001. Every later
pin is low, and the only alarm starts are the scheduled tests strictly
after k. [Joined.temporal and Joined.controlBit](../../../Rule30/TagRelayHeadStreamEdit.lean)
include every window crossing the change. The command signature is
unaltered throughout.

There are still three bits of writable state. The older word is supplied
by the initial deck, and all generated queues on these inputs fit the
verified finite codebooks. The ability to read the current instruction
does not identify the full current register at −850. An unbounded
writable queue remains open.

## Checks

```sh
lake build Rule30.TagRelayHeadStreamFeedback
make orbit_fast preload_fast
python3 -m research tag_relay_head_stream
TAG_STREAM_FULL=1 python3 -m unittest discover -s tests -p test_tag_relay_head_stream.py -v
```

The Python replay uses one finite cone with an arbitrary later
continuation. The last reported sensor tick is 68,683 in the final
sampled turn, before the next continuation can reach the sensor.
The full tests check both 22-turn histories for 111 followed by 110000.
Suppressing turn 17 causes a single observed stop at turn 18. All
sensor samples agree except for the four subsequent Holly pulses.

For these specific fifteen references, the replay also finds
distinguishing five-bit intervals at −68,532 through −68,528 on
row 965 and at ticks 68,132 through 68,136 at −850. These particular
five-bit values are a numerical check. The Lean identification proof
uses the full 15,601-sample block.
