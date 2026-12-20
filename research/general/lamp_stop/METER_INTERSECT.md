# Signal the first shared one

The detector watches one word at site zero. Two independently written
bit streams can describe membership in arbitrary sets of natural numbers.
If the sets are disjoint, the word never occurs. When they share a
position, the word **01001001** first ends at tick 102 + 150k, where
k is the least shared index. Seeing the word is enough to establish
intersection. Decoding the index from the time is optional.

```sh
python3 -m research.general.lamp_stop.meter_intersect 10101 01011
# avx512 site 0 01001001 ends at 702 first shared index 4
```

[The replay](meter_intersect.py) pads finite inputs with zeros.
A finite timeout based on the shorter length suffices for these inputs.
An infinite pair, even one on which the detector is permanently silent,
does not in general have such a bound.

## A physical AND gate

Each position takes 96 cells. The second writer controls sites
42 through 61 plus 96k. The first controls 62 through 81 plus 96k.
Each writes one of two 20-bit patterns. The selected bits themselves
are visible at sites 61 + 96k and 78 + 96k. The spacers, 20-cell
western period and 96-cell eastern period for zero padding stay fixed.

| First | Second | Record in the 14/20-cell alphabet | Physical effect |
|---|---|---|---|
| 0 | 0 | 001010 | relay, add five pulses |
| 0 | 1 | 001100 | relay, add five pulses |
| 1 | 0 | 000110 | relay, add five pulses |
| 1 | 1 | two independently written high fields | launch two pulses |

The two high fields force a report no matter what lies farther east.
Each intervening gate passes the zero-valued data register and adds
five pulses of delay. At the receiver each pulse costs 30 ticks.
The alarm consequently responds to the nearest shared one. For a
disjoint pair, any finite observation agrees with a board whose first
shared one is too far away to have reported yet.

## Arbitrary finite tables

For a row with m alternatives, allocate m gates. The first writer
selects one gate by writing a single one. The second installs all m
answers without seeing that choice. For example a selector of 2
gives 0010 in four positions, and a row of 1011 accepts that choice.
Different rows can have different tables. A binary gate can use two
alternatives, with the second operand selecting which pair of answers
to install. An accepted row k with column j reports at index mk + j.

Lean verifies the [local gate](../../../Rule30/LampStopMeterIntersectGate.lean),
[independent placement](../../../Rule30/LampStopMeterIntersectBoard.lean),
[all-time detection](../../../Rule30/LampStopMeterIntersectAlarm.lean)
and [table interpreter](../../../Rule30/LampStopMeterIntersectTable.lean).
The receiver is stationary. The selectors and table entries are initial
inputs. Autonomous generation of a universal program's next row remains open.
