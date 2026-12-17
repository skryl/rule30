# Two distant input pins with one common western rail

[Wave](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorWaveBoard.lean)
sends the Boolean function `!A && B` to the stationary `01`
detector. Both inputs are literal, independently editable sites on the
initial row. The same western rail works for all four choices and
every finite upper continuation. The compiler reads **no actual input
history**. It only needs the two-phase trace of a fixed oscillator.

[Live](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorWaveLive.lean)
isolates both operands again one tick before the decision. Flipping
either then has exactly the expected effect on the next raw gate and
the final alarm. The stationary detector and the continuing eastern
ray can subsequently be controlled independently.

## Input and timing

Choose any k ≥ 0. Write N = 16+4k. Select a westward cable length d
with d even. Use [Fork](../quiet_anchor_fork/README.md)
at launch tick N. Its western compiler is run on the constant word 2.
The real upper register in increasing physical site order is

```text
offset       0  1   ...   2N−9   ...   2N−2   ...   2N+1 and above
value        0  1   ...     A    ...     B    ...   arbitrary finite tail
```

Every omitted lower digit is zero. Let J be the fork site. The start
of that register is J−N, so the actual inputs are at J+N−9 and J+N−2.
Both can be arbitrarily far from the gate. They are seven sites apart.
[Board](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorWaveBoard.lean)
proves that changing A or B changes only its one specified site.

At time N−1 the physical sites from J−1 through J are `1,!B` and
site J+1 is A. Thus the next cell at J is
`1 XOR (!B OR A) = !A AND B`. At step N+j the westbound copy
is at J−j for each j ≤ d. The first stationary `01` occurs at
the Fork deadline exactly on input A=0, B=1. Every other input
stays silent forever.

## Why the rail is independent of the data

In a right-moving frame the front closes two sites of the gap per
tick. [Motion](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorWaveMotion.lean)
shows that the local oscillator alternates between 2 and 3 until
the wave reaches its neighborhood. The leading edge of the distant
word evolves by the ordinary west-moving frame law

```text
F(x) = (x << 2) XOR ((x << 1) OR x).
```

[Period](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorWavePeriod.lean)
checks the four ten-bit prefixes `A+128B`. After ten applications of F,
four more applications preserve each resulting low ten-bit prefix.
Higher data never enter that recurrence. Six ticks before the fork
the gap has shrunk to three, and the remaining calculation fits in
a thirteen-bit cone.

[Gate](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorWaveGate.lean)
proves that the whole effective history before N, including the last
tick, alternates `01,11`. Its second component is the OR of the two
low register bits. At N−1 the low one masks the newly computed second
bit. [Door](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorWaveDoor.lean)
proves the same controller survives even simultaneous changes of the
two operands at this last instant. The modified run reads the two
new values and the correct stationary verdict.

The gate makes one decision on a scheduled input. It supplies an
unbounded communication distance and one genuine nonlinear write.
This does not yet give repeated autonomous tag-system feedback.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorWaveLive
python3 -m research double_relay_bobbin_track_quiet_anchor_wave
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_wave.py'
```

At k = 5 and d = 12, A and B occupy initial sites 5165 and 5172.
At tick 35 the operands are at 5138 and 5139. The decision appears
at site 5138 one tick later. Python replays all four initial states
and all four changes of the computed operands, verifies every cable
cell, and checks every detector tick through 12943. Exactly one
combination of computed operands for each initial state fires, at
tick 12879. Lean proves the unbounded negative cases.
