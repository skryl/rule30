# From a signed delay to a stationary instruction tape

An ordinary Rule 30 run now joins three computations. A selected
next-letter bit from the eight-phase construction drives a signed tape.
The tape's elapsed time selects a physical zero test. Its generated
answer initializes a stationary Boolean controller with independently
supplied instructions. The same fixed 28-cell detector monitors the
entire evolution, including the startup interval.

## Try a branch

Build `orbit_fast` and `hidden_tile_pin`, then run

```sh
python -m research.track.spool.spindle_axle_dial_meter_guard 00000 1 RHFR10R c0+ --close
python -m research.track.spool.spindle_axle_dial_meter_guard 00100 1 RHFR10R c0+ --close
python -m research.track.spool.spindle_axle_dial_meter_guard 00100 1 RHFR10R c0+ --close --flip source
python -m research.track.spool.spindle_axle_dial_meter_guard 00100 1 RHFR10R c0+ --close --flip contact
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_guard
```

In these miniature inputs the source bit appears at tick 55, site
28101. The instruction c0+ copies the bit and adds it to the count.
The closing record 00. forces a pure zero test. The two runs use the
same schedule and receiver. At tick 53484, the generated bit at site
7 selects the initial register. The controller reads, holds, flips,
reads, writes one, writes zero, and reads again. Register strings
include the initial state and the result of each instruction.

| Input | Count | Contact | Register | Only report tick |
|---|---:|---:|---|---:|
| 00000 | 0 | 1 | 11100100 | 53677 |
| 00100 | 1 | 0 | 00011100 | 54541 |

The optional interventions each edit one generated site immediately
after sampling it. Either edit on the second input gives the register
and report of the first. The AVX replay checks every detector tick
through the last instruction. The Lean argument covers infinite time.

## Why the detector stays quiet before release

A [signed tape](spindle_axle_dial_meter_fold.md) supplies q2 at
T + 96mc + 12b for nominal T, scale m > 0, nonnegative count c and
final bit b. The output test is (c = 0 and b = 0). A fixed 00. record
forces b = 0 without changing the count. All the following choices use
only lengths and fixed words.

1. Append N = floor(T/110) + 2 neutral q2 instructions. Each advances
   the pulse by 326 moving rays in 216 ticks. This postpones the nominal
   arrival to D = T + 216N. The stationary detector sees a dormant
   periodic field early in the run. No spatial offset of any of its 12
   temporal phases contains the 28-bit report pattern.
2. A [heartbeat receiver](spindle_axle_dial_meter_beat.md) exposes its
   first release pin at D + 144. The controller attaches at this pin.
   Up to that tick its two driving rays share a known history on every
   branch. Inverting only this known history delivers the requested
   western continuation, independent of the answer.
3. The detector crosses several interfaces in the last 235 startup
   ticks. The proof checks overlapping windows of 96, 102 and 42 ticks.
   It follows a 14-cell half of the detector at a time to exclude the
   report word even where the other half depends on unknown data.
4. The generated cell at site 7 initializes the stationary controller
   after another 97 ticks. Each instruction lasts 288 ticks. An R
   instruction samples the register without changing it. A report
   occurs 96 ticks after the instruction starts exactly when the bit
   is high. Other instructions cannot produce reports.

## Lean entry points

The module prefix is `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeat`.

- `Port`, `Arrival` and `GuardLand` prove the physical release, site
  placement and silence for the entire prelude.
- `GuardInstall`, `GuardExterior` and `GuardScale` allow arbitrary safe
  signed tapes and positive scale. For finite stationary programs the
  far west is a fixed checkerboard and the far east is blank on the
  concrete source.
- `GuardProgram` and `GuardFixed` connect the source. The first
  construction retains every already verified source projection.
  `Fixed.snapshot` and `Fixed.zero` use separate initial rows for
  externally selected later source snapshots.
- `GuardShift`, `GuardResume`, `GuardSource`, `GuardTrial`, `GuardImpact`
  and `GuardSignal` prove the earlier causal intervention. Changing
  one raw generated next-letter bit on the live row supplies the
  corresponding alternative signed count and initializes the same
  stationary program. Its detector is silent through the remaining
  startup interval on both branches. For c0+, 00. and one R command,
  `Impact.detection` gives a single report at D + 337 for a zero input
  and eternal silence for a one input, with the same result at the
  same absolute date after overwriting the generated input cell.
- `Rule30.LampStopBorrowToggleContactRun` gives the stationary controller
  results. `ContactPeriod` includes a repeating read instruction and
  `ContactArithmetic` uses the bit as a carry or borrow in an
  independently encoded arithmetic program.

This is an intrinsic test of a generated signed count. It does not
detect arbitrary tag halting. The program still has to regenerate
the next computation and its unbounded storage on the same orbit.
The stationary Boolean controller can repeat indefinitely, but this
alone does not give repeated independent tests of the delayed count.
