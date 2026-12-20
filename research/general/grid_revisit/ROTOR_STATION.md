# A stationary detector for a generated borrow

A single pattern at sites 0 through 22 reports a [four-bit
subtractor](ROTOR_GATE.md) reaching zero. The detector can be watched
from tick zero onward. It has no input-dependent clock or timing filter.
In increasing site order the word is `01000101110000001011000`.

## Two ordinary runs

Choose any number of full laps `m ≥ 0`. The first register bit lies at
`1−T` where `T = 4352m + 1239`. One input cell, at `9−T`, selects the
initial value 4 or 5. All other initial cells are identical between
these two runs. Both continue subtracting one modulo 16 every 272 ticks.

| Physical event | Initial 4 | Initial 5 |
|---|---:|---:|
| Value after `16m+4` turns at `T−151` | 0 | 1 |
| Borrow at site −1 at `T−3` | 1 | 0 |
| Stationary word at sites 0 through 22 | First at T | Never |
| Updated high bit at site 122 at `T+121` | 1 | 0 |

Three low register bits produce the borrow. That one cell both controls
the high bit and contributes to the fixed report. A diagnostic that clears
the live 1 at site −1 cancels this report and changes the high bit to 0.

A zero during a previous lap passes somewhere else. The **lap is selected
at initialization** by translating the register relative to the detector.
The machine does not yet choose the reporting lap at runtime. Nor does
it halt physically. Its report is a reachability event.

## Why there are no false positives

A 272-cell plate and repeating 246-cell clock sections to the east
supply the register indefinitely. Every possible window internal to
this field, including every joint, misses the detector. The last 22
approach windows cross the register. A finite check covers them at
every phase needed for this approach.

The finite western patch is computed by reversing the known pressure
on the silent branch. It restores an alternating half-line ending high
at site 0 at T. Site 0 then stays high forever, ruling out the word
because its first bit is low. The initial patch works for **both** values.
Both periodic tails are fixed across all laps and installations, with
periods 2 and 4182.

## What changes if the live bit is changed?

Two further installations use the same detector and the same two
periodic tails. Each has its own finite western patch.

* **Reset** starts from ordinary value 4 and reports at the same T.
  At `T−3`, the whole infinite row is a known silent continuation
  except for the one generated borrow at site −1. Erasing only that
  cell prevents every later stationary report. The three lower bits
  continue counting. This stronger all-future erasure result uses the
  reset patch, separate from the ordinary comparison above.
* **Enable** starts from 8 or an alternative silent record differing
  at one site. Here `T = 4352m+2327`. At `T−3` the two rows agree
  from −3 east except at −1. Writing either value there chooses the
  report three ticks later in either direction. The ordinary silent
  record never reports.

The cell changes in these diagnostics are deliberate interventions.
All the ordinary histories need only an initial row and Rule 30.

## Replay and proof

```sh
make orbit_fast hidden_tile_pin
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate_station borrow 1 --laps 1
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate_station borrow 0 --laps 1
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate_station reset 1 --laps 1 --flip --extra 8704
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate_station.py'
```

The accelerated replay observes a finite interval. Lean covers arbitrary
laps and all times.

* [Field](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationField.lean)
  and [Safe](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationSafe.lean)
  establish the clock and silence in the eastern field.
* [Check](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationCheck.lean)
  and [Pass](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationPass.lean)
  check the joints and lift the last approach across arbitrary laps.
* [Station](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStation.lean)
  gives the fixed detector, the one-site inputs and all-future silence.
* [Write](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationWrite.lean)
  handles both directions of the enable diagnostic.
* [Borrow](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationBorrow.lean)
  connects the ordinary arithmetic to the live bit and its two effects.
* [Reset](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationReset.lean)
  proves whole-row recovery and all-future diagnostic silence.
* [Encoding](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationEncoding.lean)
  packages all three variants in one pair of periodic tails.
