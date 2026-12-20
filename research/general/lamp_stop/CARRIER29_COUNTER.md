# A triggered register with a 29-tick clock

This construction is independent of the experimental five-state
transition table in [Carrier 29](CARRIER29.md). Lean checks a complete
forward orbit from an explicit initial row.

Write an arbitrary bit string in adjacent 715-cell slots. Leave site 8
high and the whole stack keeps cycling, retaining every bit. Clear that
one initial cell and a wave traverses the stack from east to west.
Each encounter puts the bit in a new raw cell and delays the next
encounter by 29 ticks if the bit is one.

~~~sh
python -m research.general.lamp_stop.carrier29_counter 0101 --raise-at 2
python -m unittest tests.python.general.test_lamp_stop_carrier29_counter
~~~

For `0101`, the final port first breaks its rhythm at tick 2,016. The
third operand is zero. Raising its freshly generated zero makes the
final break occur at 2,045. The last operand is still read correctly.
The edit is a separate experiment that demonstrates causal use of a
computed cell. The ordinary run needs no intervention.

## What is physically present

Ray n denotes site t−n at tick t. At port n, the two sites t−n+1 and
t−n+2 encode a trit. If the first is high the trit is 2. Otherwise
it is the second bit. Number the operand slots from zero. At the
entrance to slot i, n = 2 + 715i.

* Initially, each slot uses only its own bit and its index modulo 29.
  Earlier operand values do not enter the encoding. In particular ray
  n+59 distinguishes the two initial alternatives at every phase.
* The left background is blank. A common 35-cell word repeats to
  the right. Each unvisited slot retains its entire 715-cell code,
  which cycles through 29 phases. A stack needs no wait bound.
* The dormant trits follow `00001212020212121212121220122`, starting
  at index (24 + 5i) mod 29. On the active board, the first
  disagreement is the start of the four-trit sequence `2121`.
* If h is the number of ones in the first i slots, the disagreement
  starts at T = 6 + 488i + 29h. At tick T, ray n+230 is one.
  At T+156 it contains the current operand. On the dormant board it
  would still be one at that phase. These are measurements in a
  moving frame, so the two ordinary sites are 156 positions apart.
* In a zero slot, setting that generated bit high leaves every other
  cell fixed at the edit time. The remaining prefix then costs 361
  ticks instead of 332. The same four trits reach the next entrance.
  All subsequent slots run with the added delay, including across an
  arbitrarily long suffix.

The raw templates below list the component plates in execution order.
Plate 0 occupies 59 rays and adds one to the clock phase. Plate 1
occupies 35 rays and preserves the phase. Both data choices use five
copies of plate 0 and twelve copies of plate 1.

| Bit | Plate sequence | Time to next slot |
| --- | --- | --- |
| 0 | `01101101101101111` | 488 |
| 1 | `00011110111101111` | 517 |

## Proof and scope

The [dormant recurrence](../../../Rule30/LampStopCarrier29Idle.lean)
advances arbitrary slot sequences by one clock tick. The separate
[zero](../../../Rule30/LampStopCarrier29Low.lean) and
[one](../../../Rule30/LampStopCarrier29High.lean) certificates check all
allowed open continuations of the four input trits. The
[forward step](../../../Rule30/LampStopCarrier29Run.lean) and
[first-arrival proof](../../../Rule30/LampStopCarrier29Arrival.lean)
join them. The [loader](../../../Rule30/LampStopCarrier29Board.lean)
proves the exteriors and input locality. The
[edit proof](../../../Rule30/LampStopCarrier29Edit.lean) and
[arbitrary suffix theorem](../../../Rule30/LampStopCarrier29Write.lean)
establish the one-cell experiment.

The delay is an unbounded tally. The stack is finite and the wave
consumes its slots in order. A controller that rereads or replenishes
the stack is still needed for that route to universality. The terminal
observation follows a moving port. No stationary halting alarm is
claimed here.
