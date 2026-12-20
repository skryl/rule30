# A generated three-bit instruction updates a second register

Seven adjacent Rule 30 cells carry **two registers and two control
bits**. Every 12,288 ticks the three-bit value selects an operation
on the two-bit value. Rule 30 writes back both results. They become
the inputs to the next operation.

The sequence can run for any number of visits. Its length is set by
the arrival of a pulse from the east. The seven sites advance one
position east per tick. An observer sampling this line is a moving
reader. The [stationary controller](METER_OVERFLOW_STATION.md) is a
different device with a detector at fixed sites.

## Replay a program

Build `orbit_fast` and `hidden_tile_pin`. From the repository root run

```sh
python -m research.general.lamp_stop.borrow_toggle_octet 8 2 0
```

The arguments select eight updates, initial control 2 and accumulator
0. The native runner reads the sites in an ordinary Rule 30 orbit.

| Tick | Key | Control | Accumulator | Next instruction |
|---:|---:|---:|---:|---|
| 144 | 1 | 2 | 0 | Decrement |
| 12,432 | 1 | 5 | 3 | Flip high bit |
| 24,720 | 1 | 0 | 1 | Flip high bit |
| 37,008 | 1 | 3 | 3 | Complement both |
| 49,296 | 1 | 6 | 0 | Decrement |
| 61,584 | 1 | 1 | 3 | Complement both |
| 73,872 | 1 | 4 | 0 | Hold |
| 86,160 | 1 | 7 | 0 | Flip high bit |
| 98,448 | 0 | 2 | 2 | Pulse arrived |

The fixed 175-cell patch on sites −143 through 31 depends only on the
initial control and accumulator. From site 32 there is a 24-site seam,
then 1,024 identical 20-cell pads per update, optionally one extra pad,
and the 16-cell pulse. The far west alternates 1 and 0, high on even
sites. The far east is blank. Changing the number of updates only
changes the pad count and the position of the pulse.

## Which sites matter

Let `k` start at zero. The first site at tick `144 + 12288*k` is
`1 + 12288*k`. Read the following seven adjacent bits in increasing
site order.

| Slot | Wire |
|---:|---|
| 6 | Accumulator high |
| 5 | Accumulator low |
| 4 | Control high |
| 3 | Control middle |
| 2 | Mode |
| 1 | Control low |
| 0 | Release key |

The key and mode are both high throughout the active part of the
program. Control `q` advances by 3 modulo 8. Its **old** value acts on
the accumulator `y` at the same step.

| Control | Result |
|---|---|
| 0, 5, 7 | Flip the high bit of `y` |
| 1, 3 | `3 − y` |
| 2, 6 | `y − 1` modulo 4 |
| 4 | Keep `y` |

For every initial pair, after eight updates the control returns and
the accumulator's high bit flips. After 16 updates both are back.
With `--payload 1`, the extra pad keeps the release key high even on
the last visit. The two registers update just as before. No claim is
made about this format after the last visit.

## Change one generated command

```sh
python -m research.general.lamp_stop.borrow_toggle_octet 8 2 0 --edit 2 4
```

The edit is a causal test on a second copy of the orbit. At tick
24,720 the control is 0 and the accumulator is 1. After sampling,
toggle only site 24,579, the control's high bit. This replaces 0 by
4, so the next operation keeps the accumulator. At tick 37,008 the
natural pair is `(3, 3)` and the edited pair is `(7, 1)`. The pulse
arrives on the same tick in both runs.

## Other control modes

Change `--key` and `--mode` to select the three-bit update. While
the pulse is pending the key `b` and mode `d` persist. For low,
middle and high bits `L, M, H` the simultaneous equations are

```text
L' = L XOR b
M' = M XOR L XOR (b AND d)
H' = H XOR carry
```

| Key, mode | Carry |
|---|---|
| 1, 1 | L OR M |
| One high | L OR NOT M |
| 0, 0 | NOT L AND NOT M |

For example, setting both to zero selects a NOR of two generated
bits to toggle a third. The controller theorem covers all four
settings. The two-bit instruction table above is for the
setting with both high. The [three-register extension](METER_CHAIN.md)
uses every setting with a different instruction table for each one.

## Lean and limits

* [Octet.seen](../../../Rule30/LampStopBorrowToggleContactOctetRun.lean)
  proves every five-site observation through the arrival.
* [Clocked.step](../../../Rule30/LampStopBorrowToggleContactOctetCells.lean)
  proves the circuit equations using only the preceding physical values
  and eastern timing. [Octet.altered](../../../Rule30/LampStopBorrowToggleContactOctetFlip.lean)
  permits a diagnostic change to any of the five sites at any earlier visit.
* [Pair.live](../../../Rule30/LampStopBorrowToggleContactOctetPairLive.lean)
  reads both registers from seven live cells. [Pair.cycle](../../../Rule30/LampStopBorrowToggleContactOctetPair.lean)
  gives the return after 8 and 16 steps.
* [Pair.observed](../../../Rule30/LampStopBorrowToggleContactOctetBoard.lean)
  supplies the finite board and periodic exteriors.
  [Pair.reprogram and Pair.exampleChange](../../../Rule30/LampStopBorrowToggleContactOctetPairEdit.lean)
  prove the high-bit intervention and the example above.

Both registers have fixed width. The timing pulse permits an
unbounded number of updates, but the seven cells cannot redirect it.
The control cycles through a fixed order. We still need a way to
write to unbounded storage, use that result to steer future control
and issue a stationary halt signal from such a computation.
