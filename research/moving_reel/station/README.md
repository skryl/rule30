# Stationary Rule 110 register with a fixed alarm

Three neighboring cells return to the same sites every 13,270 ticks.
In the default program the Rule 110 answer is physically copied to the
high site of the next triple. Every zero answer produces a fixed word
at a fixed position 1,089 ticks after evaluation. The alarm recognizes
that word at **all times**, without a clock or external steering.

This couples the [three-pin loop](../loop/README.md) to the
[stationary shuttle](../../cyclic/scan_shuttle/README.md) and the Holly Nine alarm.
The returning register carries **four states**. It cannot yet feed the
answers of a growing row to all their neighboring gates.

## One orbit

Write the inputs as `A B C`. The physical sites 0, 1, 2 hold
`C, !B, !A`. All eight initial triples work on the same western tape.
Every site to the east of 2 is free.

| Tick | First site | Physical event |
|---:|---:|---|
| 0 | 0 | Three adjacent input cells |
| 14 | −8 | Three generated cells, with the Rule 110 answer at −6 |
| 26 | −19 | Round-trip state promoted to a five-state packet |
| 156 | −79 | Chosen four-state function evaluated |
| 172 | −85 | Literal `011` or `110` written, with a second bit in the remaining packet |
| 216 | −109 | Holly launch after two rotations |
| 1,103 | −5,043 | Fixed 4,580-cell alarm word iff the returning triple is `110` |
| 13,258 | 3 | Eastbound arrival at the landing command |
| 13,270 | 0 | All three operands back at the original sites |

The first operation computes `(!R110(A,B,C), !B or C, A and B and !C)`.
Its image in cycle order is `000, 110, 001, 010`. A width-23 command
1183974 transfers the four literal words to the ordinary pair inputs
of the programmable device. Map digits 0 through 3 denote those four
triples. A table `0123` preserves the generated result. Each operation
may choose its own table **before initialization**. Width-15 command
4059 restores the new triple after the eastward flight.

For `0123`, a zero Rule 110 answer forces the next triple to be `110`,
and conversely. With general tables the alarm marks the selected
return value `110`. A constant table can therefore override that test.
At the fixed sensor −948 the marked launch removes one high from a
101-periodic signal. A 4,096-tick word recognizes this defect.
Two readings 101 ticks apart rule out false matches in the controlled
part of each flight. Every other candidate overlaps a forced blank
interval. The spatial alarm word implies this sensor trace and appears
at every marked launch.

## Verification

* [Lift](../../../Rule30/MovingReelLift.lean) and [Socket](../../../Rule30/MovingReelSocket.lean)
  verify both new commands with arbitrary eastern continuations.
* [Round](../../../Rule30/MovingReelRound.lean) composes the physical paths.
  [Station](../../../Rule30/MovingReelStation.lean) proves all returns, the
  default output feedback, and a common ultimately periodic western
  field for any one ultimately periodic program. The period may
  depend on the program.
* [Lamp](../../../Rule30/MovingReelLamp.lean) and
  [Detector](../../../Rule30/MovingReelDetector.lean) prove the exact spatial
  and temporal detection equivalences. In particular,
  `Station.answer` quantifies over every tick.
* [Native replay](moving_reel_station.py) builds enough western tape
  for the requested finite sample. It checks every sensor tick and
  the spatial word at launch times. The all-time spatial claim uses
  the Lean proof.

```sh
lake build Rule30.MovingReelDetector
make orbit_fast preload_fast
python3 -m research moving_reel_station 000 0123 0123 0123 0123 0123
python3 -m unittest discover -s tests -p 'test_moving_reel_station.py'
```

The five-round run visits `000 → 110 → 001 → 010 → 000 → 110`,
answers `01110`, and generates alarms at ticks 1,103 and 54,183.
