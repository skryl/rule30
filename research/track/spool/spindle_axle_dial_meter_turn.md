# One NOR drives a stationary program and a moving register

Set two data cells at sites 8 and 7. Call them `x` and `y`. These are
the only initial differences between the four inputs. Site 6 is 1,
so Rule 30 sets site 7 to `NOT (x OR y)` on the first tick.

That generated NOR has two effects on one ordinary orbit.

* The [stationary controller](../../../Rule30/LampStopBorrowToggleContactRun.lean)
  starts with the NOR as its Boolean register. The default one-read
  program reports exactly at tick 194 if both inputs are 0. Otherwise
  its fixed detector stays silent forever.
* The [moving octet](../../../Rule30/LampStopBorrowToggleContactOctetRun.lean)
  rereads the complement of that NOR as its mode on every visit. It
  also retains a second control `NOT x` and starts at value `6+y`.
  Both controls select the transition rule.

| x | y | NOR | Octet mode | Repeating sequence until the pulse arrives |
| --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 0 | 6, 7, 0, 5, 2, 3, 4, 1 |
| 0 | 1 | 0 | 1 | 7, 2, 5, 0, 3, 6, 1, 4 |
| 1 | 0 | 0 | 1 | 6 |
| 1 | 1 | 0 | 1 | 7, 1 |

## Replay

Build `orbit_fast` and `hidden_tile_pin` and run these commands from
the repository root.

```sh
python -m research.track.spool.spindle_axle_dial_meter_turn 0 0 9
python -m research.track.spool.spindle_axle_dial_meter_turn 0 0 9 --flip
python -m research.track.spool.spindle_axle_dial_meter_turn 1 1 9 --script RFR
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_turn
```

The first run reports at tick 194 and moves from 6 to 7. The second
flips only site 7 at tick 1, after sampling the generated bit. That
removes the report and changes the transition to 6 → 1. In both
runs the moving register starts at 6. The same different transitions
recur after every eight visits until the programmed charge runs out.
The four ordinary trajectories in the table require no intervention.

## Timing and certificates

A compact input of charge `n` has `1 + 1,024 n` copies of a fixed
20-site block followed by one 16-site pulse. An optional extra block
(`--tail`) sets a payload bit. One tick turns this train into q2 and
ordinary pads. A guard of 12 ticks and a release circuit lead to the
first visit at tick 157. Visit `k` is at tick `157 + 12,288 k`, for
`0 ≤ k ≤ n`. Read five cells from site `161 + 12,288 k` eastward.
They contain high bit, middle bit, mode, low bit and release pin.
The pin is `NOT x` before the final visit and switches on that
visit unless the payload bit is set.

The proof modules have prefix
`Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurn`.

* `Turn` proves the 197-site transfer into the actual octet code.
  `Port` proves the independent literals, first NOR and quiet detector
  at tick zero. `Train` proves the uniform pad train for all lengths.
* `Run.input` (theorem `Turn.input`) supplies the simultaneous
  register and timing input. The initial tails for a finite stationary
  controller are alternating west and blank east for all data.
* `Live` contains `live`, `branch` and `Control.read`. These give
  normal and intervened control, including all later visit values,
  stationary instructions and exact detector behavior.
* `Effect` gives the one-read example and the unequal next transitions
  after each return to 6. See `outputs` and `effect`.

The NOR is a genuine shared source of control. Its inputs are loaded
once. No later stationary instruction has yet been shown to steer the
moving octet again, and the release ends the proved interval of
register visits. This is a conditional finite-state loop with a
scalable duration. It does not prove a universal program.
