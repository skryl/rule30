# A tape that keeps growing after the program ends

Load any finite string of zeroes, ones and padding, followed by a
marker. A single Rule 30 orbit then writes fresh zero and padding
symbols in alternation forever. At checkpoint n, **all n+1 symbols
written so far are present simultaneously**. A later checkpoint keeps
each one on the same two right-moving rays.

The program can choose an independent second-pass selector for each
initial symbol, including the marker. No input supplies the number of
new positions to allocate. The initial row has a finite patch in fixed
period-12,238 left and blank right exteriors.

[Encoding](../../../Rule30/RecurrentAppendWord.lean) ·
[First and second visits](../../../Rule30/RecurrentAppend.lean) ·
[Single-site comparisons](../../../Rule30/RecurrentAppendTrace.lean) ·
[Physical rows](../../../Rule30/RecurrentAppendBoard.lean) ·
[Replay](recurrent_append.py)

## Records and addresses

The [two-pass program](../dual_tape/README.md) writes m initially chosen
pairs. In the string encoding m is the input length plus one. Read
the ordered cells directly.

| Symbol | Low, high |
| --- | --- |
| Zero | 01 |
| One | 00 |
| Padding | 11 |
| Marker | 10 |

The unique marker stays where it was written. It marks the end of the
input. Newly allocated positions lie beyond it.

Write y = site − tick in coordinates based at each launch. The
selector G appears at tick 4, site 72, from a raw Rule 30 gate. For
the programmed pairs A and B are preloads, C a second selector. The
first G is NAND of initial sites 21 and 32. Every later G is the
low result of the preceding second write.

| Pair index | Rays y | Preload | First write | Second write | Second tick |
| --- | --- | --- | --- | --- | ---: |
| i < m | −9, −5 | A B | A XOR NOT G, B XOR G | A XOR G XOR C, B XOR G XOR C | 59 |
| m + 2j | −1591, −1569 | 10 | G, G | NOT G, G | 1,139 |
| m + 2j + 1 | −404, −387 | 11 | G, NOT G | NOT G, NOT G | 327 |

The two visits are consecutive ticks on each pair of rays. The
programmed marker has low bit one, so the first fresh G is one.
The new low result is zero, the next is one, and this repeats. The
preloads and the gates of every new pair come from the same fixed
background and the advancing packet.

[The clock](../../../Rule30/RecurrentAppendTime.lean) gives a completely
specified schedule. Call the second tick of pair i in the table s(i).
Use launch turn E(0) = 0 and, for each i, compute

    p = 2^(12 × (3000 + 38 E(i)))
    q = (p − 1) / 13
    M = 1664 + s(i+1) − s(i)
    E(i+1) = E(i) + 128 + M q.

Launch i is at tick 416 + 13 E(i) and site −192 − 6 E(i).
Checkpoint n is at tick 416 + t with t = 13 E(n) + s(n). For every
i ≤ n and either of its two ray offsets y, read physical site

    −192 + t − 19 E(i) + y.

The checkpoint interval is M p ticks. Power-of-two return on the
blank side restores all old symbols. On the other side the packet
returns to the phase needed for the next launch. The first interval
exceeds 2^36000 ticks. These are mathematical sampling times.

## Following a change

[The comparison theorem](../../../Rule30/RecurrentAppendTrace.lean) inverts
just one physical cell at the completion of any fresh pair. The
following effects hold at every subsequent checkpoint.

| Address | Low edit | High edit |
| --- | --- | --- |
| Any older pair | Unchanged | Unchanged |
| Edited pair | Invert low | Invert high |
| Every later pair | Invert both | Unchanged |

[The handoff](../../../Rule30/RecurrentAppendRelay.lean) also covers a change
to either first write. It changes the corresponding second write.
The low bit then determines the next full 102-cell packet and its gate.
For a comparison starting at time zero,
[switching only site 21](../../../Rule30/RecurrentAppendContrast.lean) from
the initial NAND inputs 11 to 01 inverts both cells of **every**
pair, programmed and fresh.

## Running a short example

```sh
python3 -m research recurrent_append 1 --controls 10
python3 -m research recurrent_append 1 --controls 10 --edit 0 low
```

The first run prints `1|0_0_0_` in write order. In the second run
only site −1796 at tick 4,051 is edited. It prints `1|_1|1|1`.
Here `_` means padding and `|` represents 10. The unique marker
claim concerns the ordinary, unedited string encoding.

This replay takes 96 turns for each programmed instruction and 132
turns per allocation. It directly simulates the Rule 30 cone through
the last receiver. Each launch produces the same local values as on
the longer schedule. Only the long schedule establishes simultaneous
retention.

## Limits

The addresses follow a fixed schedule. Newly produced values have
period two and carry one bit from the end of the program. This does
not give a head that can choose an arbitrary earlier address, update
it and resume allocation. No fixed-site halt observation follows.
