# An eight-tick receiver for the moving pulse counter

Site zero alone reports the final bit of any legal finite
[arithmetic script](../../bobbin/relay/TWENTY_THREE_PROGRAM.md).
It reads a thirty-tick repeating signal from startup until the first
of two eight-tick words. Every tick belongs to the same Rule 30 orbit.

| First word at site zero, oldest bit first | Final carry |
| --- | --- |
| `01001001` | 0 |
| `11010100` | 1 |

The receiver needs no instruction counter, sampling schedule or expected
arrival time. A reader can also recover the final integer by measuring
the arrival time and subtracting the known travel cost. The proof
identifies the **first** report. It leaves later appearances of either
word unrestricted. This receiver gives finite programs an output,
while an autonomous halt signal for an indefinitely running counter
still requires a way to guarantee silence throughout every live run.

## Why a fixed site can respond

The register emits a wave in the existing twenty-ray periodic output
stock. Its leading edge passes twenty rays every twelve ticks.
In ordinary physical coordinates it advances eight cells west during
those ticks. If the final count is `i`, the front begins `12i` ticks later
and `12i` sites farther east. Catching up costs another `18i` ticks.
Each pulse therefore adds thirty ticks at a stationary site, exactly one
period of the undisturbed signal.

The [first-change theorem](../../../Rule30/LampStopMeterFirst.lean)
covers any count and either carry. At a distance of `4k` cells west of
the nominal handoff, with `k ≥ 3`, the first difference from the
[periodic background](../../../Rule30/LampStopMeterClock.lean) occurs
after `12 + 6k + 30i + 10c` ticks, where `c` is the carry. The changed
bit equals the complement of the carry.

The [physical placement](../../../Rule30/LampStopMeterStation.lean)
uses instruction sizes alone to move that site to absolute column
zero. Both exterior patterns and the initial phase of the receiver
are fixed across inputs. The site reads repetitions of
`011100100100011110101011000010` from tick zero until its first change.
[Lean checks](../../../Rule30/LampStopMeterWatch.lean) that neither
word occurs anywhere on the idle cycle, including across its boundary.

## A permanently silent input and an arbitrarily late event

A separate use of the same receiver starts on the two-sided period-20
stock. Sites `8 + 20m`, for all nonnegative `m`, are initially low.
Set any subset of those cells high. The word `01001001` appears at
site zero **if and only if** at least one pin is high. With no requests
the receiver stays silent forever. When the nearest high has index
`m`, the first word spans ticks `5 + 30m` through `12 + 30m`. Farther
pins have no effect on that report.

The [launch proof](../../../Rule30/LampStopMeterWire.lean) identifies
the very same front as an arithmetic output with carry zero. The
[stream proof](../../../Rule30/LampStopMeterLine.lean) allows any
number of requests, including none. Finite request lists use finite
patches of the same periodic material on both sides. These requests
are literal input pins. Their positions are supplied at initialization.
The theorem does not make those requests into generated halt events.

## Replay

```sh
make orbit_fast
python -m research.general.lamp_stop.meter_beacon 10+ 01+ 10- P 00+
python -m research.general.lamp_stop.meter_beacon --wire 00001011
python -m unittest tests.python.general.test_lamp_stop_meter_beacon
lake build Rule30.LampStopMeterLine
```

The arithmetic example increments twice, decrements once, tests
positive, then uses that generated carry to increment the cleared
register. The first word ends at tick 141582 with carry zero and one
pulse. In the second example the first request is at index four, so
the same word ends at tick 132. The replay inspects every tick of one
column. Its simulation limit is separate from the detector.
