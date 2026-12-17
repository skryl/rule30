# The last generated symbol can reverse the clock

Use cyclic appendants `0`, `01`, starting at phase zero.
Read one symbol and advance the phase on every command. Append
the current word only for a one. For any n ≥ 0, put P = `01`
and start with

```
1 a 1110 P^(2n) b 11111
```

The two letters a and b are independent. Let J = 39 + 10n.
After exactly J commands the queue consists of **one generated
symbol**, in phase one. That symbol is one if a = b and zero
otherwise. At tick T = 35 + 572J, site 10 of an ordinary Rule 30
orbit holds this symbol. On a diagnostic copy, flipping only that
cell at T reverses the outcome for every input and every n.

## The two sweeps and the last commands

The first 12 + 4n pops consume the complete initial word. The next
queue, made entirely of appendants, is

```
0 P^a 0 P 0 P^(2n) 0^b P 0 P 0 P
```

Consuming its 13 + 2a + 4n + b letters gives `0^a P 0^(2n) G_b`
in phase 1−b, with G₀ = `0 P 0` and G₁ = `P 0 P`. The long
middle now consists of freshly written zeros. Consuming the
prefix `0^a P 0^(2n)` leaves G followed by `0` if a = b and P
otherwise. The remaining 12 − 3a − b commands reduce this bounded
word to the claimed singleton. The [sweep proof](../../../Rule30/CompassQueueFlareDriftCrossLastSource.lean)
and [singleton proof](../../../Rule30/CompassQueueFlareDriftCrossLastSingleton.lean)
also exclude an earlier empty queue.

## Installation and fixed alarm

Use the [Flare field](../flare/compass_queue_flare.py) with initial bit
`bit(38+i)` at site i. Set sites 24 + 286J and 25 + 286J to
1−a and 1−b. The position depends only on the input length.
Each operand changes one cell. Both exterior periods are 143.

Observe **site 2 at every tick beginning at zero**. Report the
first two consecutive zeros, dated by the second zero. On a
live branch the word `01111011111` repeats forever. On a
terminating branch the first report occurs at T + 15, exactly
when command J + 1 empties the queue in the readout below.
No clock or input parameter is needed by this detector.

For n = 1 the variable sites are 14,038 and 14,039.

| a b | Site 10 at tick 28,063 | Queue at command 50 | First report | First report after flip |
| --- | --- | --- | --- | --- |
| 00 | 1 | 01 | never | 28,078 |
| 01 | 0 | empty | 28,078 | never |
| 10 | 0 | empty | 28,078 | never |
| 11 | 1 | 01 | never | 28,078 |

## Reading the continuation

At T + 15 read site 2. A one means phase zero and `01`. Advance
five ticks. A zero following a one means phase one and `1`.
Advance six ticks. Two zeros mean empty. This gives every subsequent
queue through the first empty queue, or forever. The [continuation
theorem](../../../Rule30/CompassQueueFlareDriftCrossLastResult.lean) includes
the edited orbit, which evolves freely after the single change.

```sh
python3 -m research compass_queue_flare_drift_cross_last 1 01
python3 -m research compass_queue_flare_drift_cross_last 1 01 --flip
```

The replay checks each clock tick and separately runs the source
program from command zero. Earlier samples of site 10 at ticks
35 + 572j for j < J are all high. The physical circuit computes
the comparison early and transports its result. The proof identifies
the actual singleton and all later commands. It gives no physical
readout of each earlier queue and covers only the input family above.
