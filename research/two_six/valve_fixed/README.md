# A five-cell stationary alarm for two live tests

[Fixed.simulation](../../../Rule30/TwoSixValveFixedSimulation.lean) is a
`Two.Realizes` proof for the six-instruction restoring loop of
[the moving layout](../valve_rotor/README.md). It accepts arbitrary
natural input counters. The stationary word **10111** occupies
physical sites **3 through 7**. No external schedule, frame location
or width is needed to monitor the alarm.

| Experiment | Exact set of hit ticks |
|---|---|
| Ordinary orbit | {7} if X is positive and Y is zero, empty otherwise |
| Complement the first zero exit at site 8 on tick 6 | {7} if X and Y are both zero, empty otherwise |

The ordinary orbit has no interventions. At tick 6, physical sites
6, 7 and 8 contain `1, [Y>0], [X=0]`. The local update at site 7
computes `NOR([Y>0], [X=0])`. Thus the actual first branch wire
controls the halt. The counterfactual changes that wire alone and
reverses eventual detection whenever Y is zero.

## Why the alarm cannot fire later

The alternating left tail fixes site 0 high. This remains true
after either experiment. From tick 6, the pinning theorem forces
site 4 high within 18 more ticks. The second symbol of the detector
is zero. A finite kernel check on initial sites −24 through 31
covers every earlier tick for all eight flag and edit assignments.

[Fixed.minimum](../../../Rule30/TwoSixValveFixedSharp.lean) rules out shorter
contiguous stationary words anywhere on this encoding if they report
the (1,0) halt at tick 7 and remain silent on all three nonhalting
Boolean inputs. The (1,0) and (0,0) rows differ only at site 8.
A four-site window missing the forward cone cannot distinguish
them. For each of the remaining 18 placements the proof exhibits a
nonhalting orbit with the same window.

## Raw configurations and limits

The program starts with DECX, then tests Y on the nonzero arm.
A positive Y takes INCX and INCY, returning to the original state.
Entering with X zero takes a second DECX and returns immediately.
One-hot labels and all register digits are present at the four
instruction dates in each live lap. The moving configuration
readout and the stationary alarm are separate properties.

The left period is 01 indexed outwards. The right tail is blank.
The first 32 sites hold the small controller and a blank gap.
Beginning at site 32, the 17-cell payload blocks carry the binary
predecessors. A final marker ends the scan. With
`w = 1 + floor(log₂(max(1,X,Y)))`, the finite patch uses
`32 + 17(w+1)` cells. At ticks 0, 6, 7 and 8 the timing slots are
read in the right-moving frame. A full return of the nonnegative
suffix after a dyadic multiple of 64 permits arbitrary repetition.

The loop restores the counters and tests the initial positivity
flags. Its possible halts are bounded by seven ticks. In particular
this construction leaves net counter growth and arbitrary programs
open.

## Verification

```
lake build Rule30.TwoSixValveFixedSharp
python -m unittest discover -s tests -p test_two_six_valve_fixed.py
python -m research two_six_valve_fixed 3 0
python -m research two_six_valve_fixed 0 0
```

The replay uses a physical light cone for the alarm and its edited
comparison. Tests also reconstruct the control and binary registers
on one lap for inputs up to 198 bits. Lean proves all subsequent
laps and the unbounded absence of false alarms.
