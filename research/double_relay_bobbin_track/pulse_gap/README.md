# Generated gates across growing gaps

Read **only site 2** of one unedited Rule 30 orbit. A fixed temporal
test identifies each distinguished visit, the Boolean result and its
completion. Successive visits get arbitrarily far apart. One generated
bit influences a second gate 37 ticks later, and the second influences
a third 56 ticks later. These two transfers use the same physical site.

The western preparation is an infinite, computable stream. It sets the
primary spacings independently of the data. The gates determine whether
a second marker appears eight ticks after each start. The construction
does not provide periodic western material, and no invariant yet
identifies all the later values with an unbounded queue.

## The one-column test

1. Find every `110` at site 2, with the first bit at time t.
   It is a primary marker if there was no `110` exactly eight ticks
   earlier. Ignore negative start dates.
2. A primary marker is a distinguished visit precisely when there
   was also a primary marker at t−18. The other markers keep the
   channel active during the waits.
3. At t+3, read the bit at site 2. It is the actual gate value at
   site 3 on tick t+2.
4. If another `110` starts at t+8, completion is t+8. Otherwise it
   is t. The decision is available by t+10.

This takes at most the 37 consecutive readings from t−26 through
t+10. No clock phase or visit number is supplied. All starts,
including those in the intervals between visits, obey these rules.

Numbering distinguished visits from zero, the first starts at 18.
The gap to visit i+1 is 37+19i. The corresponding completion gap
is between 29+19i and 45+19i, inclusive. The proof applies on
the entire infinite run and also to allowed diagnostic changes.

## A real three-gate path

At sites 1 through 121 put the bits, least significant first, of
117398 for input zero and 117382 for one. Only site 5 differs.
Everything farther east is arbitrary. Use the same western material
for both. The first three visits give the following physical values.

| Input | Site 3 at 20, 57, 113 | Site 2 at 21, 58, 114 | Completion dates |
| --- | --- | --- | --- |
| 0 | 0, 0, 1 | 0, 0, 1 | 26, 63, 111 |
| 1 | 1, 1, 0 | 1, 1, 0 | 18, 55, 119 |

The diagnostic proof covers all eight choices of input a and two
replacement bits b and c. The first gate really generates a at
tick 20. Replacing only site 3 then by b makes the second gate
generate b at tick 57, independently of a. Replacing just that
second bit by c makes the third gate generate the complement of c
at tick 113, independently of both earlier values. Taking b=c=a
leaves the entire ordinary orbit unchanged. The first completion
is early iff a and b are high. The second is early iff c is high
and a=b. The third is late iff c is high.

[Relay](../../../Rule30/DoubleRelayBobbinTrackPulseGapRelay.lean) proves
`pins`, `reports`, `timing`, `unedited`, `ordinaryPins` and
`ordinaryDates`. [Program](../../../Rule30/DoubleRelayBobbinTrackPulseGapProgram.lean)
and [Pins](../../../Rule30/DoubleRelayBobbinTrackPulseGapPins.lean) check the
control and all required forward cones in Lean's kernel.

## Physical mechanism

The control column at site 0 is high except for low pulses. Issue a
pair at each primary start t and t+8. Begin at zero. Before question
i use one primary spacing of 18, then use i+1 regular spacings of
19 before the next short spacing. For instance the first primary
dates are 0, 18, 37, 55, 74, 93 and 111.

The western columns are determined by this control alone. Compute
site −1 by XOR of consecutive control bits. To find each next
column to the west, take the next bit of the current column XOR
the OR of the current bits of this column and its eastern neighbor.
The initial row takes the time-zero bit of every column. In the
replay, a prefix through −T suffices for a horizon T. Increasing T
leaves the previous prefix unchanged.

At every primary start, sites 1 and 2 are `01`. Denote sites 3 to 6
by u,v,w,z. Two ordinary ticks generate

```text
site 3 = u AND (v OR w)
```

The following tick copies this value to site 2. The optional
second marker is suppressed precisely when this gate is high and
v XOR (w OR z) is high. Clearing the generated gate restores the
second marker. For the aperture `1ab00` at sites 3 through 7,
the two adjacent generated bits are OR(a,b) and NAND(a,b).
The optional marker appears iff a=b. Setting the first generated
bit high makes that marker compute AND(a,b) instead.

The western clock remains exact even if the eastern cells from
site 3 onward are changed at primary starts and two ticks later.
This is robustness to diagnostic changes. The ordinary examples
have no such changes.

* [Wall](../../../Rule30/DoubleRelayBobbinTrackPulseGapWall.lean),
  [Reset](../../../Rule30/DoubleRelayBobbinTrackPulseGapReset.lean) and
  [Drive](../../../Rule30/DoubleRelayBobbinTrackPulseGapDrive.lean) prove
  the clock and repeated return to `01`.
* [Read](../../../Rule30/DoubleRelayBobbinTrackPulseGapRead.lean),
  [Edit](../../../Rule30/DoubleRelayBobbinTrackPulseGapEdit.lean) and
  [Reply](../../../Rule30/DoubleRelayBobbinTrackPulseGapReply.lean) prove
  the single-column test, gate and causal veto.
* [Pulse](../../../Rule30/DoubleRelayBobbinTrackPulseGapPulse.lean),
  [Logic](../../../Rule30/DoubleRelayBobbinTrackPulseGapLogic.lean) and
  [Carrier](../../../Rule30/DoubleRelayBobbinTrackPulseGapCarrier.lean)
  classify starts and completions, prove the two-input calculation
  and establish the growing intervals.

## Why add regular pulses?

[The simpler rows](../../../Rule30/DoubleRelayBobbinTrackPulseGap.lean) place
only the primary markers at 9i(i+1), optionally paired. They show a
limitation of using a long high control as a wait.
[Idle](../../../Rule30/DoubleRelayBobbinTrackPulseGapIdle.lean) proves
that 18 consecutive highs freeze site 3 low, and the simple rows
always read zero from visit two onward. The version with regular
pulses avoids this particular lock. The values beyond the first
three distinguished visits still depend on the raw orbit.

## Replay

```sh
python3 -m research double_relay_bobbin_track_pulse_gap --carrier 0
python3 -m research double_relay_bobbin_track_pulse_gap --carrier 1 --replace 0 0
python3 -m research double_relay_bobbin_track_pulse_gap --carrier 0 --replace 1 1
python3 -m research double_relay_bobbin_track_pulse_gap 0 1
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_pulse_gap.py
lake build Rule30.DoubleRelayBobbinTrackPulseGapRelay
```

The fourth command uses the simpler two-operand row. Replacement
indices count detected visits from zero. The Lean namespace is
`Rule30.DoubleRelay.Bobbin.Track.PulseGap`, including subnamespaces
`Plan` and `Carrier`.
