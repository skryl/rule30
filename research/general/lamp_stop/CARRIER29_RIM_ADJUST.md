# A controlled carry that keeps the full count

The [29-tick register](CARRIER29_COUNTER.md) stores an unbounded natural
number `k` as a physical delay. A fixed command can now leave it alone or
round it up to even. The second command adds one only if the **computed**
count is odd. Rule 30 sends the resulting magnitude and low bit together
to the next port.

| Command d | Incoming k | Outgoing quotient | Outgoing low bit | Value |
| --- | --- | ---: | ---: | ---: |
| 0 | 2q | q | 0 | 2q |
| 0 | 2q+1 | q | 1 | 2q+1 |
| 1 | 2q | q | 0 | 2q |
| 1 | 2q+1 | q+1 | 0 | 2q+2 |

For example, the tally of `1011` is three. With command one, the second
58-tick delay period appears in the outgoing signal and the marker says
even. No cell is changed during the computation.

## Where to check

Start at ray `n` when the incoming register is ready. Ray `j` means
physical site `t−j` at tick `t`. Seven 715-site zero slots extend the
signal, then 2,784 more sites convert its clock to period 58. At the
entry row the two command templates differ only in rays
`n+5005 ≤ j < n+5333`. The initial installer rewinds this template through
the earlier clock history. This locality statement applies at register
entry, without a claim about single-cell control in the initial row.

At ray `j = n+7789`, inspect the pair at sites `t+1−j,t+2−j` at ages
`5567 + 58r` for `r = 0,1,…`. It stays `00` until the outgoing quotient.
The first nonzero pair's first bit is the complement of the outgoing low
bit. [Run](../../../Rule30/LampStopCarrier29RimAdjustRun.lean) proves the
arithmetic. [Board](../../../Rule30/LampStopCarrier29RimAdjustBoard.lean)
proves the signal law for all incoming counts with any western continuation.
The input can be the result of a [register program](CARRIER29_RIM_CHOICE.md).
The new clock differs from the original register clock. Reusing the whole
corrected count in another identical instruction remains open.

## Stationary observation

For an input consisting of 140 copies of a word of weight `h` followed by
one more bit `b`, two copies of the [fixed detector](CARRIER29_RIM.md)
suffice. The first hit is at offset zero if there is no carry, or offset
12 on a carry. The payload is always the original bit `b`. The tick is a
length-dependent constant plus `16994h + 281(d AND b)`. The detectors
themselves do not need the tick. [Seen](../../../Rule30/LampStopCarrier29RimAdjustSeen.lean)
and `Adjust.stationary` prove that all earlier ticks are clear from
initialization and the first offset is unique. Both commands report an
answer on every input. This test alone cannot indicate nontermination.

## Replay

```sh
python -m research.general.lamp_stop.carrier29_rim_adjust 1011 1
python -m research.general.lamp_stop.carrier29_rim_adjust 1 0 --stationary
python -m research.general.lamp_stop.carrier29_rim_adjust 1 1 --stationary
python -m research.general.lamp_stop.carrier29_rim_adjust 0 1 --stationary --index 0
python -m unittest tests.python.general.test_lamp_stop_carrier29_rim_adjust
```

The first command reports four. For the single-bit input `1`, disabling
the correction gives the first hit at tick 117,784, offset zero. Enabling
it gives tick 118,065, offset 12. The fourth command starts with `0` and
changes one generated cell during execution. This separate intervention
also gives the later hit.
