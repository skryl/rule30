# A common stationary decision for all four control settings

For every r there is one receiver calendar shared by **2^r independent
labels times four control settings**. Two separately supplied bits both
affect the decision. One fixed eight-phase cyclic tag system, one
unit-stride Rule 30 clock, one tap, one capture tick, one receiver
program and one deadline work for all inputs of each width. No label or
control bit enters the choice of that calendar.

[Square.all](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareFree.lean)
proves that a stationary `01` at sites 0 and 1 first occurs at the
deadline exactly on the halting branch. On the other three branches
it stays absent forever. The [encoding is injective](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareDistinct.lean).
The label changes the tape and physical command history. The two active
bits determine the decision.

This combines the two active bits of [Four](../quiet_anchor_four/README.md)
with the unbounded label capacity of [Axis](../quiet_anchor_axis/README.md).

## A literal source with two marked fields

Write m = r + 2·floor(log₂(r+1)) + 14. Each field contains a binary
digit x and three guard bits. All fields use seven binary letters
before Weave X encoding.

| Field | Letters | Generated binary word |
|---|---|---|
| Ordinary | `0 !x 0 0 0 x 0` | Empty |
| Marked for zero | `0 !x 1 1 0 x 0` | `101101` iff x = 1 |
| Marked for one | `0 !x 0 1 1 x 0` | `101101` iff x = 0 |

Exactly two fields carry marks. Their positions and polarities are
fixed by width. [Cells](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareCells.lean)
uses Four's same scanner. Each field starts and ends low. Both types of
marked field have three ones. Therefore the first literal X and Y consume
56m and 56(m+2) commands. The first generated X opens after K = 112m+112
commands, regardless of the input.

Express each control bit as a mismatch with its field's polarity. The
four settings have the following exact behavior.

| Controls | Generated tape before X encoding | Contact | Fixed alarm |
|---|---|---|---|
| 00 | Empty | 0 | First at deadline |
| 01 | 101101 | 1 | Never |
| 10 | 101101 | 1 | Never |
| 11 | 101101101101 | 1 | Never |

Every nonempty generated tape writes itself again. This is a nonlinear
decision since the XOR of the four outputs is one.

## Why a suitable pair of fields always exists

Color all 2^m vertices using only the clock. Start with the **unmarked**
word for each vertex v. Let A(v) be its initial Quiet age. At phase i,

```text
F(i,v) = reference on tap K+2 at age A(v) + 2^(K+98) + 1 + D·i
D      = 2^9 · (2^32−1)
d      = 2^56
P      = 2^(K−7)
```

Increasing i by one implements the first-coordinate translation from
0 to 1. Increasing it by d does the same in the second coordinate,
holding the first low. Adding P complements the whole coloring. In
particular, 2d divides P.

A square is nonlinear when the XOR of its four colors is one.
[Obstruction](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareObstruction.lean)
proves there are many nonlinear squares in two fixed directions at
some phase. The proof uses the following contradiction.

1. Suppose every pair has few nonlinear squares at every phase up to P.
   The difference along any direction other than the first then has
   few bichromatic edges. By the [cube count](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorAxisCount.lean)
   its minority color is rare.
2. [Tilt](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareTilt.lean)
   proves that these strong majorities cannot switch from one phase
   to the next because the adjacent cubes coincide on half their vertices.
   Thus every such direction has a fixed dominant difference.
3. [Subtract the linear form](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareLinear.lean)
   made of those differences on the half with first coordinate zero.
   The cube count again forces the residual there to have a strong
   majority h(i).
4. The second-coordinate translation makes h(i+d) equal h(i) XOR
   the fixed second difference. Applying twice gives period 2d,
   contradicting h(P) = !h(0).

Every nonlinear square has a unique low or a unique high. There are
eight exceptional corner and polarity possibilities. Keep the largest
class and add P to the phase if needed to make its exception low.
[Corners](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareCorners.lean)
and [Choose](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareChoose.lean)
give a bounded search for one orientation and phase i ≤ 2P with
at least 2^(m−1) / (32·(m−1)²) matching labels. This is at least
2^r at the stated width. Select a label using the r-bit index and
insert the two controls separately.

## Clock and causality

[Rank](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareRank.lean)
shows that adding both marks raises the initial age by a constant C
depending only on their positions and polarities. The common
[contact tick](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareClock.lean)
is T = 2^(K+98) + 1 + D·i − C. It is odd, so the stationary receiver
fires on a low. Every [prepared board](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareStation.lean)
has the same periodic exteriors and the same strict west at capture.
The initial west may depend on that input's earlier raw history.

* [Generated](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareGenerated.lean)
  preserves all K earlier raw commands. An actual first-generated X
  pulse occurs on the capture ray at an input-dependent U < T.
  Changing just this cell reverses capture and every repetition spaced
  2^(K+3) ticks thereafter. The west can change under this early edit.
* [Resume](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorSquareResume.lean)
  tests a separate single-cell flip at T. This reverses the future
  fixed alarm, leaves the first resumed head low and reverses the next.
  The external tail-counter update changes by 32, the actual appendant
  length on a live branch. Both readings use a common retry parameter
  2^98 and the Quiet continuation by zeros after halt.

The finite calibrations can be enormous. The program is specialized,
the appointment is known in advance and the command counters are
external. The earlier intervention proves a causal path to the raw
capture, with no assertion about the alarm after that earlier edit.
Unknown-time admission on arbitrary programs remains open.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorSquareResume
python3 -m research double_relay_bobbin_track_quiet_anchor_square
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_square.py'
```

Lean covers every width. Python verifies literal FIFO behavior,
including all field positions, polarities, labels and controls through
m = 4, and the arithmetic clock margins. A separate physical replay
uses rank 7 with small single-bit age offsets and no FIFO. It finds
three complete squares and tests all twelve boards. Earlier readings
at tick 129, site 6679 reach one contact at tick 257, site 6807.
Exactly three boards show their first stationary `01` at tick 17289.
All twelve pass both single-cell tests.
