# Exponentially many paired inputs at one stationary appointment

Fix any number r of label bits and one extra, independent control bit b.
[Axis.all](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisFree.lean)
encodes all 2^(r+1) inputs as distinct Rule 30 rows. They share the
**same eight-rule source, unit clock, capture ray, tick, receiver program
and alarm deadline**. Each label admits both choices of b. On b = 0 the
source halts and the detector first sees `01` at sites 0 and 1 on the
deadline tick. On b = 1 the source keeps generating `101101` forever
and the detector never fires.

The label bits vary independently of the control. They change the
physical command sequence. Only the control determines the eventual
decision. [Four](../quiet_anchor_four/README.md)
uses the same eight rules for a different function where two bits
both influence the decision.

## Source and field layout

Use m = r + floor(log₂(r+1)) + 6 blocks. Each has seven binary letters,
expanded by Weave to 56 X bits. A block with data x and marker h is

```text
0 !x h x 0 h 0
```

Exactly one block carries h = 1. Its position depends on width only.
All unmarked blocks start and end in state zero and write nothing.
The marked block, also starting and ending in state zero, writes
two copies of `101` iff x = 1. The initial X and intermediate Y
take 56m and 56(m+1) actual cyclic tag commands. The first generated
X therefore starts at **K = 112m + 56** on every branch.
[Source](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisSource.lean)
proves the two generated copies reproduce at every subsequent sweep.

## Choosing the labels before the control is supplied

Search using the all-unmarked version of each m-bit field vector x.
Let A(x) be its Quiet initial age. For each integer i color the cube

```text
F(i,x) = reference at tap K+2 and age A(x) + 2^(K+50) + 1 + D·i
D      = 2^9 · 65535
P      = 2^(K−7)
```

Two identities drive the selection.

* Flipping the first label from 0 to 1 adds D to A. The upper
  half-cube at i is the lower half-cube at i+1.
* Advancing by P complements every color since DP is 65535 half-periods.

Consequently the high count changes by at most half the cube per
step and must enter the interval [1/4, 3/4] of its size before a
full complement. The [edge bound](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisCount.lean)
says the number of bichromatic edges is at least the smaller color
class. Its induction splits the cube into halves. The crossing edges
cover the difference of their high counts. The rest follows by adding
the bounds within each half.

[Balance](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisBalance.lean)
now gives a coordinate j with at least 2^m / (4m) bichromatic
edges. At least half have a common direction. Complement the entire
cube by P if necessary so the direction is low to high. The
[bounded search](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisChoose.lean)
finds a phase i ≤ 2P and axis j with at least 2^m / (8m) qualified
edges. Their other m−1 coordinates are the eligible labels. The
chosen m guarantees at least 2^r such labels. Use the r-bit label
as an index into this list, then insert the separately supplied b at j.

Setting both marker fields in block j adds the same amount
C = 2·(256² + 256⁵)·2^(56j) to every initial age.
[Clock](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisClock.lean)
takes the common contact time T = 2^(K+50) + 1 + D·i − C.
Each pair now still has the selected colors. Search and adjustment
use neither the input label nor b.

## Physical connection and limits

[Station](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisStation.lean)
gives finite preparations with shared periodic exteriors. Their
strict west agrees at T. Earlier control patches may differ.
[Distinct](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisDistinct.lean)
recovers the entire label and b from equality of physical rows, using
the actual earlier command elapsed time and the final tape.

[Generated](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisGenerated.lean)
retains all K prerequisite commands. The physically generated pulse
appears on the capture ray before T. Reversing that single cell
reverses the common capture and every repetition after r′·2^(K+3)
additional ticks. Separately, reversing the capture itself reverses
the stationary verdict. It also leaves the first resumed head low
and changes the next raw head, switching a 32-bit appendant in
[Resume](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisResume.lean).
This uses one common retry parameter 2^50 and the Quiet zero
continuation on empty input.

The strict west after the earlier pulse intervention is unrestricted,
so the earlier edit alone makes no promise about the final alarm.
The command reader uses external counters. The appointment is still
set before installation and the bounded reference search is enormous.
This result does not admit an arbitrary unknown halting time.

## Verification

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorAxisResume
python3 -m research double_relay_bobbin_track_quiet_anchor_axis
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_axis.py'
```

Lean verifies the full construction. Python checks full-size literal
cyclic tag steps, including all field choices up to m = 4, and the
timing inequalities. A separate physical fixture at rank 5 uses
small single-bit age offsets with no FIFO. It selects three matched
labels and replays six distinct raw rows. All meet at tick 65,
site 5271. Exactly the three low contacts lead to the first fixed
`01` at tick 13257. Every branch passes both intervention tests.
