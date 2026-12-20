# One generated bit selects two controls

A moving register makes a complete eight-state cycle while a stationary
program reads, changes and reports a bit. One generated Rule 30 cell
determines both which cycle runs and the stationary program's input.
The number of visits can be arbitrarily large.

Run the compact example from the repository root with the ordinary
orbit simulator and the inverse preparation tool built.

```sh
python -m research.track.spool.spindle_axle_dial_meter_dual 8 RFR
python -m research.track.spool.spindle_axle_dial_meter_dual 8 RFR --flip
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_dual
```

The normal run starts from the stationary program, fixed release
circuitry, 1,024 identical 20-site pads per count unit, then one
16-site q2 pulse. A finite program has the same alternating west and
all-zero east backgrounds for all counts. The only change needed to
vary the count is to vary the number of pads. An optional extra
payload pad (`--tail`) delays q2 by another 12 ticks.

For the default payload and a positive count, the first release pin is
high. In the diagnostic run `--flip` changes exactly site 9 at tick 576.
Here are the measured values on the same row layout.

| Output | Ordinary orbit | One-cell intervention |
| --- | --- | --- |
| Stationary input at site 7, tick 578 | 1 | 0 |
| Stationary register at site −19 with read, flip, read | 1100 | 0011 |
| Only fixed-detector report | tick 771 | tick 1,347 |
| Moving register on visits 0 through 8 | 2 5 0 3 6 1 4 7 2 | 2 2 2 2 2 2 2 2 2 |
| Release pin on visits 1 through 8 | 1 1 1 1 1 1 1 0 | 0 0 0 0 0 0 0 1 |

The simulator samples visit 0 before applying the edit. The edit is a
causality check. Neither continued program execution nor subsequent
register visits use simulator input.

## Physical layout

At visit `k`, tick `576 + 12,288 k`, read five adjacent sites starting
at `5 + 12,288 k`. West to east these contain the high and middle
register bits, a mode bit, the low bit, and the release pin. At visit 0
the word is `0110b`. Two ticks later site 7 is `b`. All sites west of
7 match the preparation of the stationary program for either value of
`b`. The detector was silent through those two ticks and during the
whole preceding setup. The moving information, meanwhile, continues
on the right.

For count `n` and payload `v` the normal visit-`k` value is
`(2 + 3 k) mod 8` for `0 ≤ k ≤ n`. The pin is high before the last visit
and equals `v` at the last visit. In particular with no extra payload
pad, the stationary controller gets the positive-count test. With a
positive count, toggling just its first physical pin makes the moving
register stay at 2 and reverses the later pins. A stationary program can
use hold, flip, clear, set and read operations. Its detector has an exact
all-time characterization for that program.

## Lean proof

All dual modules have prefix `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDual`.

* `Dual`, `Start`, `End`, and `Land` establish the five physical cells,
  two-tick handoff, western continuation and detector silence.
* `Pads` and `Run` supply the actual q2 train. `standalone` and
  `Journey.read` give the simultaneous observations using
  [the octet recurrence](../../../Rule30/LampStopBorrowToggleContactOctetRun.lean)
  and [the stationary controller](../../../Rule30/LampStopBorrowToggleContactRun.lean).
* `Edit` and `Freeze` prove the exact one-cell support, the changed
  [moving control](../../../Rule30/LampStopBorrowToggleContactOctetFlip.lean),
  and the changed stationary launch on one trial.
* `Tape`, `Program` and `Fixed` replace the short q2 train with the
  [signed tape](spindle_axle_dial_meter_guard.md) driven by a generated
  eight-phase next-letter mark. `Fixed.first` includes the earlier
  cyclic-tag projection. `Fixed.closed` uses the signed sum alone for
  the number of visits and a zero final payload. The absolute origin
  of the first visit then depends on the known setup length.

The normal positive-count branch always starts in the cycling mode.
The frozen branch above is demonstrated by a diagnostic edit. A
physical program that selects between these two modes while the
remaining count is positive would be stronger. The stationary
receiver consumes the first pin. There is no return from its later
instructions to the moving register here. Successive indexed
eight-phase snapshots still require separate initial rows. This does
not establish cyclic-tag halting or universality.
