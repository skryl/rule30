# A stationary alarm with a second calculation

The [moving arithmetic register](METER_STATION.md) can now share one
fixed detector with a [programmable register](WRITE.md). The
detector starts at tick zero and stays on throughout. Both calculations
use the same unedited Rule 30 orbit.

For example, let the first register compute OR on two literal cells.
If either input is high the first alarm is at tick 196,609. If both
are low a second register can compare unsigned words of any width.
It signals exactly when the first word is smaller. For four-bit words
that alarm is at tick 197,938. If neither test succeeds the detector
stays silent forever.

## What is installed

The first calculation uses OR or NAND. Its public arrival tick T is
1 + 196,608n, with n = 4k + 1 for OR and n = 4k + 3 for NAND. Changing
the input pair changes only the two raw cells at 7 − T and 8 − T.
The entire western preparation is identical across all four inputs.

The second machine starts 81 ticks after T. It has one register at
site 61 and a tape of 288-tick instructions. H keeps the bit, F flips
it, 0 and 1 overwrite it, and R reports a high bit and preserves the
register. Instruction n, counted from zero, can signal at
T + 81 + 288n + 96. Arbitrarily many such instructions can follow.
Which READ first sees a high depends on the actual register history.

| First calculation | What the proof guarantees |
| --- | --- |
| True | The first hit is exactly T. No later behavior is required. |
| False | Every hit is exactly a high READ, with no other hits at any time. |

The installer uses the single silent input of the public gate as a
reference for fitting the continuation. This preparation does not
inspect the actual input pair, evaluate the second program, or choose
which READ should fire. The continuation has its own chosen initial
register bit. A transferred answer that could choose between two
different live continuations remains open.

## One local test

At every tick the following two alternatives are tested simultaneously.
Each is a fixed predicate on raw sites 0 through 96.

* The [ten-site test](METER_STATION.md) matches, site 44 is low, sites
  61 through 67 are `0001011`, and 81 through 96 are `1110010111011100`.
* Sites 44 through 71 are `0010101011000111100110000100`.

Strings run from west to east. Neither test needs the arrival date or
an instruction index. The additional conditions on the first test
eliminate accidental matches during handoff, operation, and after the
last command. The sign of the arithmetic result still comes from the
computed bit at site 0.

| Lean argument | What it checks |
| --- | --- |
| [Quiet](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextQuiet.lean) and [Gate](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextGate.lean) | Both tests miss before T. At T the first register determines the event. |
| [Feed](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextFeed.lean), [Seat](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextSeat.lean) and [Gap](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextGap.lean) | The common preparation delivers the desired program on the silent branch, without hits in the intervening 81 ticks. |
| [Sensor](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextSensor.lean) and [Resume](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextResume.lean) | The first test cannot match during the second calculation. Only high READs can signal. |
| [Wire](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextWire.lean), [Script](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextScript.lean) and [Math](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollNextMath.lean) | Detector locality, literal inputs, fixed exteriors for finite tapes, every hit on the continuation, and comparison or overflow. |

All finite tapes can use an alternating western exterior. The eastern
exterior has period 20. The `--fixed` option chooses the same exterior
phases across gate choices and delays. The stream theorem also allows
arbitrary infinite programs. Such a stream can require infinitely much
initial information. It gives no general finite compiler for an
unbounded computation. The first delivery date and all instruction
slots are fixed at installation. Universality remains open.

## Replay

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lamp_stop.borrow_toggle_after or 0 0 --less 4 5 9
python3 -m research.general.lamp_stop.borrow_toggle_after or 1 0 --less 4 5 9
python3 -m research.general.lamp_stop.borrow_toggle_after or 0 0 --less 4 9 5
python3 -m research.general.lamp_stop.borrow_toggle_after or 0 0 --script R1RRFRH0R
python3 -m unittest tests.python.general.test_lamp_stop_borrow_toggle_after
lake build Rule30.LampStopBorrowToggleContactOctetFieldRollNextMath
```

The first three runs respectively give a later hit, an immediate hit
at T, and silence over the sampled interval. The script produces hits
at 197,362 and 197,650. Replay samples all ticks through the final
command and an optional `--extra` interval. Lean covers all later times.
