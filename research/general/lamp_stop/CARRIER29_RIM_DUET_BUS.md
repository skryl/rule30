# A selected bit controls a whole word

After the first stationary [Route](CARRIER29_RIM_DUET_ROUTE.md)
reply, a row can expose all 16 two-input truth tables of the selected
header and each successive operand. The probes have a fixed spacing,
independent of the values. Lean verifies this for every finite word
length and every selected command in the bank. The finite replays
check the layout and the first several physical operations.

## A concrete run

Set the selector inputs to `0,1`, leave the count input empty and load
two words, `0101` and `1100`. The first [reply](CARRIER29_RIM_DUET_FAN.md)
arrives at tick 149,998. It selects the second word. The leading `1`
is the header and `100` are the operands.

| Physical observation | Unmodified row | Diagnostic inversion of the header |
| --- | --- | --- |
| Header at first contact | 1 | 1 before the inversion |
| AND with each operand | 100 | 000 |
| XOR with each operand | 011 | 100 |
| OR with each operand | 111 | 100 |

The [native replay](carrier29_rim_duet_bus.py) reads all 48 gate cells.
In the separate diagnostic it inverts only site −469 just after
sampling the header. No operands are changed.

## The clock

A word of length `n` begins with the header `p`. Store each later
operand `q` as `q,!q`, and close the word with `!p`. This uses `2n`
Fan cells with exactly `n` high literals. The address cost of every
record is `75n`. A record can therefore be chosen before any of its data
are known. For an input of length `m`, the board contains `46m` dummy
records and two words for each possible input weight. The selector adds
`75n` units of delay when `(!a) AND b` is true.

Let `T` be the first answer time. Each operand pair adds exactly 183
periods of delay. At operand `i`, counting from zero, the incoming lag
is `183i + p`. For each [probe](../../../Rule30/LampStopCarrier29FanCheck.lean)
with age `a` and ray offset `r`, the replay reads one cell at

~~~text
tick = T + 2596 + 5307i + a
site =    −1552 − 2175i + a − r
~~~

The observer uses the first answer and the operand index. It never
counts the preceding data bits. For a family of increasing word sizes,
choose `n = 2 + 203k` and pad unused operands with zero. Both exterior
phases then agree with the original two-bit Route layout.

## Why every operand works

The [command format](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteBlock.lean)
pairs each operand with its complement. The header and its own
complement surround all these pairs. The delay through a complete
command is independent of the stored data. The [selector](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteVector.lean)
chooses command `2h+F`, where h counts the high input bits and F is
the two-pin result. The padded layout guarantees room for every
possible selection with at least `2m+2` commands for m input bits.

The [physical gate](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteBus.lean)
uses the residual delay when the pulse reaches the next slot. Compare
that delay to the smaller possible arrival time. Equality encodes
the complement of the header. The pulse and operand determine the
result at a fixed cell for each truth table. The same induction covers
a diagnostic change of the header in a separate run. The [patch proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteVectorPatch.lean)
aligns both backgrounds for the padded sizes above. With the trigger
disabled the stationary receiver never answers.

## What remains

Each pair preserves the incoming header delay. The final complement
cancels it. The gate results are visible in the physical evolution.
The next pair still receives the original delay, so a gate result has
yet to replace the header or choose the next record. The wave consumes
fresh space and eventually traverses the unselected records too.

~~~sh
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteVectorPatch
make orbit_fast
python3 -m research.general.lamp_stop.carrier29_rim_duet_bus '' 0 1 0101 1100
python3 -m research.general.lamp_stop.carrier29_rim_duet_bus '' 0 1 0101 1100 --edit
RULE30_BUS_WIDE=1 python3 -m unittest tests.python.general.test_lamp_stop_carrier29_rim_duet_bus
~~~
