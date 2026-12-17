# Two bisections and a repeated live pulse

[Bisect.all](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectFree.lean)
gives one calendar for a nonlinear two-control stationary detector on
each of 2^r labels. Its calibration inspects at most **2K−66 cube
phases**, where K counts the literal cyclic tag commands before the
first regenerated X. The earlier [Square search](../quiet_anchor_square/README.md)
allowed 2^(K−6)+1 phases.

The generated X supplies a raw marker at an input-dependent time U.
The **same Rule 30 trajectory** shows its value again at one fixed
time P, then its complement at the common capture time T. Flipping
either earlier cell changes a later command. Flipping both restores
that command and the entire upper half of the moving frame. A separate
edit at capture reverses the future stationary alarm.

## Cost and width

Use the same eight-phase scanner and seven-letter fields as Square.
Let m = r + 2·floor(log₂(r+4)) + 10 and K = 112m + 112. The initial
tape has 56m bits. There are two marked positions. The other m−2 bits
encode a label. A marked digit differing from its chosen polarity
contributes one copy of `101101`. All nonempty outputs regenerate.
Both matches together yield the empty tape and a stationary `01`
at the deadline. In all other cases that pattern stays absent.

Positions, polarities, calibration phase, capture location and deadline
depend only on m. So does the correspondence between r-bit indices
and labels. [Distinct](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectDistinct.lean)
proves that the physical initial rows distinguish every label and both
marked digits. Even the earlier marker date U distinguishes them. The
common P and T remove this variable timing at the receiver.

Each query inspects a Boolean cube of 2^m unmarked reference ages.
The [clock](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectClock.lean)
uses the same reference F as Square, with

```text
d = 2^56                 h = 2^(K−7)
q = K−64                 z = K−7
h = 2d · 2^q             h = 2^z
```

F(i+h) complements F(i). A step of one moves the first coordinate
from zero to one. A step of d moves the second coordinate from zero
to one when the first coordinate is zero.

1. [Test](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectTest.lean)
   each derivative except the first. It must have fewer than
   2^(m−1)/(4·(m−1)) minority values and retain the majority it had
   at phase zero. An immediate failure selects phase zero.
2. On the half with first bit zero, subtract the phase-zero majority
   linear form and record the majority sign of the residual. At a
   passing phase the sign is strong. The signs at 0 and h differ.
   [Bisect](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectPhase.lean)
   q times on the grid of step 2d to find a neighboring pair of
   different signs. The endpoint values suffice even if the sign
   changes many times. At least one endpoint or the midpoint fails
   the test, since two successful d steps restore the same sign.
3. Bisect z times on the unit grid from zero, clamping to that
   failed phase. At the transition from pass to fail some derivative
   has too many minority values. Overlap on half the vertices rules out
   a switch between two strong majorities.
4. [Gate](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectGate.lean)
   only needs that phase and its antipode. One orientation gives at
   least 2^(m−1)/(32·(m−1)²) complete squares with one shared low
   corner, enough for all 2^r labels at this width.

[Budget](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectBudget.lean)
constructs a transcript with q+z+5 slots, including repeated or
unneeded phases. Agreement on these cubes alone preserves the answer
even if every other color is changed. The phase count is linear.
The cube size and actual evolution times can still be enormous.

## Three contacts and a resumed write

[Pulse](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectPulse.lean)
preserves all K raw command readings and proves U < P < T on the
installed board. The common pulse P = T − 2^(K+2) and capture T
repeat every 2^(K+3) ticks on the same right-moving ray.
[Veto](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectVeto.lean)
shows that a single flip anywhere on that ray through P reverses
all these repetitions.

[Resume](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectResume.lean)
takes the next two command samples after T using the same retry
parameter 2^98. The first is low. The second is high exactly on
a nonempty output. Flipping U alone or P alone preserves the low
and reverses the second sample. This changes the external tail
counter by 32, the length of the corresponding appendant. The paired
edit at U and P restores both samples.

[Station](../../../Rule30/DoubleRelayBobbinTrackQuietAnchorBisectStation.lean)
proves the independent capture intervention. At T the strict west
agrees across the family, and flipping just the capture bit reverses
the future stationary decision. Earlier edits may disturb that west.
The U and P interventions certify later raw commands, with no claim
about the fixed alarm after those earlier changes.

This family uses fixed periodic exteriors, an input-dependent
preparation from strict history and a known appointment. The scanner
and regenerated words are specialized. Extending it to an unknown
halt time with arbitrary sources remains open.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorBisectResume
python3 -m research double_relay_bobbin_track_quiet_anchor_bisect
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_bisect.py'
```

Lean covers all widths. Python tests a synthetic clock with 272 and
329 bisection rounds, exhaustive short clocks, and full literal FIFO
edits of the marked input digits. A separate reduced-rank physical
fixture uses three single-bit age digits at rank six. It finds the
common gate with queries 0, 16, 8, 12, 4, 2, 1. For all four inputs
it replays three samples at tick/site 69/6639, 197/6767, 261/6831,
checks the one- and two-flip experiments, and verifies the stationary
outcome through tick 17417. Only input 01 gives a first stationary
`01` at tick 17353. The first fixture sample is a prior ray repeat.
The connection to a generated X at full width is proved in Lean.
