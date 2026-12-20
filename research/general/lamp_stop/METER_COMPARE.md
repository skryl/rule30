# Compare two streams at site zero

Enter two binary words of the same length, most significant bit first.

```sh
python3 -m research.general.lamp_stop.meter_compare 101011 101001
# avx512 101011 > 101001
# Site 0 11010100 ticks 585 through 592
```

Look only at consecutive values of site 0, starting at tick 0. Stop at the
**first** of these two words. Later words are irrelevant.

| First word | Result | Last tick, for first differing position k starting at 0 |
|---|---|---|
| 01001001 | left smaller | 102 + 120k |
| 11010100 | left larger | 112 + 120k |
| Neither ever | equal | none |

These results apply to arbitrary infinite streams in lexicographic order.
For a finite pair of width n, extend both with zeros. If n is positive
and neither word has ended by tick 112 + 120(n − 1), the values are
equal and the station stays silent forever. Empty words agree. For
arbitrary infinite inputs no finite timeout suffices.

## Which cells hold the inputs?

The entire initial row west of and including site 20 repeats one
20-cell background. Each pair of digits k occupies sites
21 + 76k through 96 + 76k. In increasing site order the first 45 cells
depend only on the right operand and the next 31 only on the left.
Changing a digit writes a field. The original digit itself is visible
at site 64 + 76k for the right operand and 89 + 76k for the left.

[The installer](meter_compare.py) cuts each operand's own template at
the same boundary. Zero chooses 00010 and one chooses 10000 in the
[14/20-cell alphabet](../../bobbin/relay/bobbin_relay_rail_twenty_three_field.py),
listed from east to west. The template for a pair of zeros forms the
fixed 76-cell eastern period. Neither writer has to see the other
stream or compute a flag.

## Why the first difference wins

* Both equal cases pass either value of a moving register unchanged
  and add four clock periods. Each period costs the listener 30 ticks.
* Either unequal pair creates a fresh register with the first operand's
  digit and two periods. It works for **any** continuation to the east.
  This is why a less significant mismatch cannot spoil a result.
* The nearest mismatch therefore crosses exactly k equal pairs before
  reaching the [stationary receiver](METER_BEACON.md). Its first word
  reports the result. The detector requires no phase or digit index.
* When the streams agree everywhere, any proposed finite observation
  is identical to that on a board with a mismatch far enough away that
  its first report is still in the future. This proves silence for all
  time from the Rule 30 light cone.

Lean checks the [four local transitions](../../../Rule30/LampStopMeterCompareSlot.lean),
[separate writers and fixed periods](../../../Rule30/LampStopMeterCompareBoard.lean),
[all-time signal law](../../../Rule30/LampStopMeterCompareAlarm.lean)
and [unsigned integer specification](../../../Rule30/LampStopMeterCompareOrder.lean).
The comparison is physical and the two streams are supplied at
initialization. Making a universal machine generate its own halting
condition on the same orbit remains open.

## Does the equal prefix really use the generated bit?

Yes. After a first mismatch at position m, choose any earlier position
k with equal digits. On this return path one cell carries the complement
of the first operand's bit at m. Its tick is `30 + 48(m − k − 1)` and
its site is `20 + 76(k + 1) + tick − 2`.

A separate diagnostic run flips only that cell. The first report at
site zero then gives the **opposite order**, with the same number
of pulses. Its last tick moves ten ticks earlier or later according to
the new bit. This holds for arbitrarily many remaining equal digits.

```sh
python3 -m research.general.lamp_stop.meter_compare 101011 101001 --change 1
```

The ordinary run gives `11010100` ending at tick 592. Changing the low
at site 296 after tick 126 to a high gives `01001001` ending at 582.
Locating the mismatch is part of this diagnostic only. The ordinary
receiver still watches just site zero from startup.

Lean checks the [single-cell intervention](../../../Rule30/LampStopMeterTap.lean),
[the trace through the changed report](../../../Rule30/LampStopMeterTapReport.lean)
and [every matched position](../../../Rule30/LampStopMeterTapCompare.lean).
