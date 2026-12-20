# A generated sum drives another addition

Write three bits and two equal-width binary numbers on one initial
Rule 30 row. The three bits enter a full adder. Its **sum bit** becomes
the incoming carry for a second, arbitrarily long addition. The second
adder emits each binary digit and signals overflow at site zero.

A separate control experiment changes **one generated cell**. For
complementary summands it reverses every later sum digit and the
stationary alarm. The two runs start with exactly the same row.

## Watch it

From the repository root run

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lamp_stop.quint_wake_total 111 1011 0100 --compare --alarm
```

The three initial ones have sum bit 1 and carry bit 1. The second
addition receives the sum bit. Its two operands are 11 and 4.

| Run | Raw second input carry | Binary result | First vertical `10010001001` at site 0 |
|---|---:|---|---|
| Ordinary Rule 30 | 1 | 10000 | Ticks 340192–340202 |
| One-cell intervention | 0 | 01111 | Never |

The native replay scans through tick 340444. The
[all-time proof](../../../Rule30/LampStopQuintWakeRippleEditAlarm.lean)
covers every later tick too. Drop `--compare` for ordinary evolution
alone. Drop `--alarm` for the smaller installation without its receiver.

## Follow the signal

These are absolute physical sites on the example with the receiver.

| Tick | Site | Event |
|---:|---:|---|
| 0 | 113349, 113360, 113376 | Independently writable input cells |
| 6840 | 111135, 111374 | Generated sum and carry |
| 10550 | 109900 | Another copy of the sum. Only the diagnostic flips this cell |
| 11880 | 109455 | Second adder receives the sum |
| 13232, 15572, 17912, 20252 | 109000, 108220, 107440, 106660 | Sum digits, low bit first |
| 21240 | 106335 | Final carry |
| 340192–340202 | 0 | Detector word on the ordinary orbit |

Reading the whole number needs scheduled taps. Overflow needs just the
fixed eleven-bit word in one column, watched from tick zero. The
receiver is prepared for the operand width and launch spacing. It
does not use the three input values or the carry.

## How it works

Four [launch](QUINT_WAKE.md) variants put three independent literal
bits into the moving register. The first two pins always have offsets
9 and 20. The fixed template extends into 848 sites of ordinary stock.
The register keeps the first bit and a phase in 0 through 3. Its low
and high digits appear at offsets 75 and 314 exactly 6840 ticks later.
The phase advances modulo four every 90 ticks.

| Launch | Third pin | Low phase bit | High phase bit |
|---|---:|---|---|
| [Parity](../../../Rule30/LampStopQuintWakeActTriple.lean) | 19 | Second input | Even parity |
| [Majority](../../../Rule30/LampStopQuintWakeActMajority.lean) | 15 | Majority | Complement of third input |
| [Carry first](../../../Rule30/LampStopQuintWakeActAdder.lean) | 30 | Carry | Sum |
| [Sum first](../../../Rule30/LampStopQuintWakeActTotal.lean) | 36 | Sum | Carry |

The example uses the last row. Its phase is exactly the number of
high inputs. A [fixed projection](../../../Rule30/LampStopQuintWakeRippleLink.lean)
transfers the low bit to the [ripple adder](QUINT_WAKE_MEET.md).
The launch also works with each of the
[16 two-input instructions](../../../Rule30/LampStopQuintWakeActFull.lean).

For each new digit pair, equal bits set the next carry to their
common value. Unequal bits pass the incoming carry. During that
same interaction another raw cell gives the sum. The
[operand strip](../../../Rule30/LampStopQuintWakeRippleTape.lean)
is prepared backwards from local commands and blank stock. The
boundary history used in that preparation is independent of the
incoming carry. Rule 30 then runs forward without any reloads.
[Lean proves the integer equality](../../../Rule30/LampStopQuintWakeRippleMath.lean)
for every finite width.

## Why the intervention matters

An output cell can correlate with a decision without influencing it.
Here, a [single changed site](../../../Rule30/LampStopQuintWakeRippleEditGate.lean)
produces the opposite carry while preserving the
[entire remaining operand tape](../../../Rule30/LampStopQuintWakeRippleEdit.lean).
The [receiver proof](../../../Rule30/LampStopQuintWakeRippleReport.lean)
also checks observation windows crossing the edit time.

An arbitrary run of unequal digit pairs propagates this change to
[every sum and the alarm](../../../Rule30/LampStopQuintWakeRipplePropagation.lean).
An equal pair can overwrite the carry. Try `111 1010 0100` to see
that case. This gives unbounded finite carry propagation on one
orbit. The operands still come from a finite prepared strip.
Autonomous capture of the entire output word as another operand,
and indefinite program-controlled reuse, remain open.
