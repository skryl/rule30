# Ferry · one moving ray for many generated mark times

The site 2 oscillator follows `01111011111` until a generated
mark causes the first missing high. The following tick gives the
first stationary `0011` on sites −2 through 1. On unmarked inputs
the exact pulse train continues forever while the Queue keeps
writing. Both detections are intrinsic to the ordinary Rule 30 run.

The input family is the nonregular Tide promise. Choose any capacity
B. Every promised tape of length at most B uses the same initial
head ray q, data interval, oscillator and first possible loss time.
Here q means the moving address of the inspected generated head.
The address of the earlier initial head can vary.

## A moving one-bit memory

At tick zero put the register at m, with any bit and arbitrary
higher cells. Use the following wall on sites m+j for j negative.

* Cell j = −1 is zero.
* All remaining cells read bit `(−2−j) mod 120` of
  `0xfed54093f9141e321fa8a47c3d75e4`, least significant bit first.

After eleven ordinary ticks the register is at m−3 and every cell
below it again equals the shifted wall. This repeats indefinitely.
The last 22 western cells initially pack to `0x4f5d7`, with the
lowest site first. After the eleven ticks the nine sites beginning
at m−11 pack to `19 + 256 b` for the stored bit b.

The wall survives even if every cell from a moving boundary
eastward is replaced after **every tick**. Within one relay, use
these offsets from its starting position m.

| Local tick | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| First free offset | 1 | 1 | 1 | 2 | 1 | 0 | −1 | 0 | −1 | 0 | −1 | −2 |

The final offset is exactly one cell above the next register.
The finite transition table in `WatchHeadCanalFerryChannel` checks
both values and every admissible exterior. In particular, a later
high on the original eastward ray is irrelevant.

## Common oscillator and timing

Use K = floor(Duel.budget(B)/4) + 1 and T = 11K+4. Choose the moving
ray q = pin(T)+3K+4 with pin(T) = 159+104T. A contact at time 4u
is at q+4u. Give it K−u relays, four final ticks to release the
stored bit and 7u ticks over zeros. Both the time and the arrival
position are independent of u.

    4u + 11(K−u) + 4 + 7u = T
    q + 4u − 3(K−u) − 4 − 7u = pin(T)

The western half-lines agree across the entire capacity for all
t ≤ T at sites below 142+72T+32t. For either active-token placement
at fixed neutral prefix and length, the whole western row strictly
below the contact coincides, and this remains true strictly below
each later register. Flipping just that register reverses the
outcome at any of the stages. Cutting the actual generated mark
also removes every marked parse there and restores the oscillator
in its original phase forever. Every positive loses its first high
at 209T+314.

The installer chooses u using only the neutral prefix and remaining
length. The active token placement enters through the actual raw
launch rank. Equal lengths admit arbitrarily many distinct contact
times as B grows, including inputs with arbitrarily many active
generations. The western preparation near the contact still depends
on u. Each board inspects one prepared contact. The repeated relays
preserve its value and suppress exterior disturbances. Finding the
first unknown marked contact among many remains open.

## Reproduction

Import `Rule30.WatchHeadCanalFerryShield`. The main theorems under
`Rule30.SparseTag.Tide.Ferry` are `works`, `spread`, `shared`,
`veto`, `continuing`, `unbounded`, `inseparable` and `shield`.
The stand-alone wall is `Rule30.Cable.Ferry.Held.forever` and the
stronger intervention theorem is `Channel.Stream.held`.

    python -m research watch_head_canal_ferry
    python -m unittest test_watch_head_canal_ferry.py

The small replay uses a toy upper word and the physical oscillator.
K=2 places q at 2873 and samples at ticks 0, 4 or 8. Positives give
a first loss at 5748 and a first alarm at 5749. The tests also
replace the full unprotected suffix at every tick of every relay.
The SparseTag coupling and infinite negative behavior are proved
in Lean.
