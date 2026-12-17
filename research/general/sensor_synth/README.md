# Programming the rescan controller

The [373-tick controller](../sensor_orbit/README.md) can realize every sequence of
eight decisions from just thirteen data cells. The clock and both
backgrounds are the same for all 256 choices. A different layout uses
two distant input cells to compute a delayed half adder and later
recover both operands.

## Replay

    python3 -m research sensor_synth --check
    python3 -m research sensor_synth --trace 11001101
    python3 -m research sensor_synth --trace 01100000010101111100
    python3 -m research sensor_synth --adder 1 0

The check evaluates the finite-word recurrence for all 256 short
traces and all four adder settings. Each individual example also runs
the actual Rule 30 detector cone on every tick.

## Choosing the first eight branches

Read an eight-character target in chronological order, with its
first character the lowest bit of a byte u. Load entry u of the
table at sites 5 through 17, lowest bit first, then zeros to the right.
For example, 11001101 gives entry 179 and data word 0x81. The detector
reports at ticks 6, 379, 1498, 1871 and 2617 and at no other tick
before 2984. Each one follows the incoming path and each zero the
outgoing path of the same stationary controller.

[SensorRescan](../../../Rule30/SensorRescan.lean) proves `Rescan.prescribed`,
`samples`, `reports` and `paths` for all choices. The 13-bit table lives
in [RescanLanes](../../../Rule30/RescanLanes.lean). To check it,
[RescanTable](../../../Rule30/RescanTable.lean) evolves sixteen words together
inside one natural number, spacing them 3072 bits apart.
[RescanProof](../../../Rule30/RescanProof.lean) proves that the first 2618 bits
of each lane contain enough information for all eight samples. Each
round loses at most 373 bits of guaranteed agreement. Seven bits
remain at the eighth sample.

## Two raw inputs after a quiet interval

Use the layout in [SensorLate](../../../Rule30/SensorLate.lean), then set sites
5656 and 5696 to a and b. Those are the only two cells that vary.
The detector stays silent through tick 23504 for every pair. Each
following reading occurs at site 1. Forty ticks later the same value
appears at site −24. The path decision occurs thirty ticks after each
reading.

| Tick | Reading |
| --- | --- |
| 23505 | a XOR b, the sum |
| 23878 | a AND b, the carry |
| 24251 | NAND(a,b) |
| 24624 | NOT a |
| 24997 | NOR(a,b) |
| 25370 | b |
| 25743 | a |
| 26116 | a |
| 26489 | NOT a |

A one gives a report. No other tick before 26856 can report.
[SensorAdder](../../../Rule30/SensorAdder.lean) proves the exact two-cell
variation in `Plan.Adder.apart`, the calculations in `adder` and `read`,
the branch choices in `branch` and detector timing in `quiet` and
`reports`. The arithmetic labels describe the input-output behavior.
These equalities do not identify an internal decomposition into gates.

## Longer targets

[SensorPlan](../../../Rule30/SensorPlan.lean) proves an exact certificate checker
for any finite target and any candidate natural-number data word. Its
`Plan.samples` theorem gives an equivalence. Success implies the exact
detector behavior at every tick of the checked interval by
`Plan.reports`. The script can search beyond eight decisions, starting
from the table and trying changes farther to the right. It rechecks
the whole target after each change and replays the physical cone on
success. `--seed` and `--limit` control this search.

The search for longer targets has no general success guarantee. The
verified eight-decision compiler and the delayed adder establish finite
behaviors. Neither proves arbitrarily long positive delays, a general
program compiler or universality.
