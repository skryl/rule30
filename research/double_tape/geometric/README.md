# Two geometric counters with a signed zero branch

One Rule 30 row carries arbitrary magnitudes A and N, an independent
two-bit operand B and a direction bit P. N is stored as the distance
to **one endpoint**. Every positive pass moves one unit from N to A
and restores the control region. At zero, the live N flag selects a
signed update of B modulo four.

At pass m, for every `0 ≤ m ≤ N`, the exact observations are

| Tick relative to 129,280 m | Physical observation |
|---------------------------:|----------------------|
| 0 | The geometric state is (A+m, N−m). Stationary cell 200 reports whether A+m is positive. |
| 24 | The two operand cells read B. |
| 5,911 | The N-zero flag is high exactly when m = N. |
| 5,922 | The same pair reads B on positive passes and B±1 on the zero pass. |
| 129,280 | After a positive pass the full input contract holds for (A+m+1, N−m−1). |

P high selects increment. P low selects decrement. There is no
external change between passes. The flag and output are observations
at fixed sites in the frame moving one cell right per tick.
[Theorem `geometric.run`](../../../Rule30/DoubleTapeGeometricPair.lean) proves
all these sample values. The last line follows from `Couple.step`.

The transfer direction is fixed. The proof stops at the zero pass's
signed result. A reusable instruction after zero, an independent
choice of which magnitude to change, and general program control
are still open.

## Encoding

Choose any spacing parameter `w ≥ A` and let
`o = 202 (64 w + 1)`. The entire region below `o + 184` starts on
the familiar period-101 stock except for a clear at
`200 + 12,928 A`. The right half starts on phase-58 stock, with a
17-bit control word at `o + 184` through `o + 200` and a clear at

```
o + 5521 + 116352 N
```

The control word depends only on B and P. It is the low 17 bits
after 58 ticks of the [autonomous pair](../branch/README.md)
with Q = P, R = 0, T = S = NOT P and B's low and high bits on 185
and 184. At tick t, ray j means site `o + t + j`. The N-zero flag
is ray 200. B is the bit on 185 plus twice the bit on 184.

An earlier right endpoint can be placed by clearing one cell, even
if the old endpoint remains. [Theorem `shorten`](../../../Rule30/DoubleTapeGeometric.lean)
compares the two runs. In coordinates based at o, every ray below
201 agrees up to the gate. Both copies read the same B, then one
holds it while the other performs the selected increment or decrement.
`Couple.leftWrite` and `Couple.rightWrite` allow independent shortenings
of either geometric magnitude at any restored boundary. Those are
diagnostic interventions.

## Why the arithmetic sees the endpoint

A pass uses eight returns of the upper arithmetic region, each 16,160
ticks. It also spans 64 geometric steps of 2,020 ticks. The extra two
geometric steps in the endpoint encoding align arrival with the
arithmetic phase.

[The incoming-front proof](../../../Rule30/DoubleTapeGeometricFront.lean)
determines rays 184 through 203 at offset 5,910. The bit at 202
distinguishes a positive residual from zero. The next tick writes the
zero flag on ray 200. [The finite gate](../../../Rule30/DoubleTapeGeometricGate.lean)
checks the ensuing 12 ticks for both directions, every B, both flag
cases and all 64 assignments of the six remaining bits in the light
cone. Thus no hypothesis about the trailing material is needed.
[The timer invariant](../../../Rule30/DoubleTapeGeometricTimer.lean) proves
restoration on every positive pass, independently of every site below
the operand. This permits the separate growing counter on the left.

## Replay

```sh
lake build Rule30.DoubleTapeGeometricPair
python3 -B -m unittest discover -s tests -p 'test_double_tape_geometric.py' -v
python3 -B -m research double_tape_geometric 0 1 3 --up
python3 -B -m research double_tape_geometric 1 3 0 --shorten 2
```

The first example holds 3 on the positive pass, then increments to
0 on the zero pass. The second clears a closer endpoint while leaving
the original one in place. It observes (1,2), (2,1), (3,0) and a
final decrement of 0 to 3. The replay measures both distances and
all three raw samples from a single exact cone. Use `--through 0`
to inspect just the first pass for a large input.
