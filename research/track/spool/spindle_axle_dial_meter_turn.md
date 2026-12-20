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

## Let an eight-phase source choose the release date

The stationary program starts at tick 1. The same tick starts a
separate signed program to the east, driven by an actual next-letter
mark. One neutral command and at most 1,023 fixed pads bring its
nominal completion time into phase with the moving register. That
register is already updating while the source runs.

```sh
python -m research.track.spool.spindle_axle_dial_meter_turn_stock 0 0 00100 1 c0+ 00.
python -m research.track.spool.spindle_axle_dial_meter_turn_stock 0 0 00100 1 c0+ 00. --flip source
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_turn_stock
```

For these short inputs the source emits 1 at tick 56, site 1,355,113.
With `--flip source` only that generated cell changes. The first 73
moving observations agree. At tick 897,181 the 74th pin is 1 on the
normal run and 0 on the edited run. On both runs the register and
mode still follow the same trajectory. Both runs report the initial
NOR at tick 194. This detector does not announce the late pin.

The additional `TurnStock`, `Prime`, `Attach`, `Poll` and `Signed`
modules construct the joint input. Seven fixed cells force the one
high bit required at the seam of the inverse preparation for every
finite eastern program. `TurnProgram` and `TurnFixed` specialize the
construction to the eight-phase tape. For the two indicated signed
instructions, `Stock.Fixed.logic` identifies the first data-dependent
pin with `x XOR next-letter-bit`. Its sampling tick is determined by
program length alone. The simple replay uses a small illustrative tape. Lean covers
the full fixed universal source. Arbitrarily indexed snapshots still
require different initial rows.

The altered continuation is checked in `TurnResume`, `Modify`,
`Checkpoint`, `Cause` and `Impact`. At a cut after the source edit
but before its influence can reach the register, the existing register
is paired with the new eastern deadline. For every nonempty safe tape,
`Stock.after` identifies the actual later observations from the first
data-dependent visit through the changed final release. In particular
`Stock.Fixed.cause` proves that the single generated-mark edit changes
the specified moving pin on the fixed eight-phase snapshot. This proof
does not prepare a replacement receiver after the edit.
