# How much can two moving sensors compute?

A fixed pair of sensors with shared finite control recognizes arbitrary
two-counter termination on a field with just **one moving marker**.
The marker travels in a straight line, up to rounding. It never reacts
to the sensors. Both sensors start at the origin. Together they take
one bit of input per move, from one sensor at a time.

This is a test of the observation model used in
[Prism](TWIN_GATED_BUNDLE_CHAIN_ESCORT_PRISM.md). The example uses a
different table and a different medium. It preserves the geometric
constraints on the two paths, including the relation that fixes the
second ray from the first. The example shows why these constraints
alone cannot locate the computation inside Rule 30. It says nothing
about the impossibility of other detectors.

## What performs the computation?

The marker starts at site 543348 n. At tick t its site is

```text
543348 n − floor(173058 t / 370290).
```

A radius-one rule implements this with blank cells and a single
occupied cell. The occupied cell advances its finite phase, shifting
one site west on overflow. Each sensor sees only occupancy.

In the proof, measure both distances to the marker in units of 543348
cells. Call them X and Y. They start at n and n. The common controller
cannot inspect a distance. It can detect zero by reading the marker.
Both sensors keep moving west on every step. One can gain on the
marker while the other falls behind it.

Each transfer goes to the first zero on the decreasing side. When Y
is being consumed the controller also retains the number of moves
modulo six. There is no other count in the table.

| Operation | Change in X | Change in Y |
| --- | ---: | ---: |
| Load | −1 | 4 |
| Transfer back | 2 | −1 |
| Increment first counter | −2 | 14 |
| Increment second counter | −2 | 21 |
| Zero branch | −2 | 7 |
| Decrement first counter | −4 | 7 |
| Decrement second counter | −6 | 7 |

Initialize n = 2ˣ 3ʸ. Loading gives (0, 5n). The transfer back
gives (10n, 0). In general the instruction boundary at age t has

```text
(X,Y) = (2N,0)       N = 5 · 7ᵗ · 2ˣ · 3ʸ.
```

At the boundary the controller knows N modulo six. Divisibility by
two and three tells it which counters are positive. Each live branch
in the table consumes X exactly and leaves the next N in Y, including
a factor of seven for the new age. The next transfer back restores
the same representation. The halt instruction stops on arrival at the
boundary. Every active instruction takes a positive finite number
of moves. This gives both directions of the termination equivalence.

## Geometric check

Put L = 24686 and use the coordinates (k, R, F). The date is
370290 k and the sites are the date minus 543348 R and 543348 F.
Thus X = n + R − k and Y = n + F − k. For a row (a,b) of the
table, let u = L(a+b). Take the fixed displacement

```text
Δk = u − a       ΔR = u       ΔF = u + b − a.
```

Every displacement takes at most 200 billion ticks. Each sensor
moves strictly slower than one cell per tick. The two paths obey

```text
L F + (L − 1) R = 2 L k.
```

[The geometric comparison](../../../Rule30/TwoProbeWallPrism.lean)
checks the actual Prism slope, displacement and reflection formulas
on this sublattice, with the first sensor's constant offset removed.
There is no need for a position, clock, separation or meeting test.

## Scope and verification

A fixed 719-label interpreter needs at most 8,628 joint control states.
Only the marker's initial position varies with the encoded instance.
The [fixed theorem](../../../Rule30/TwoProbeWallFixed.lean) uses the
[CM2 convention](../../../Rule30/TwoCM.lean) of Dudenhefner,
[FSCD 2022, Definition 2 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
The reference supplies undecidability of CM2 halting. The Lean code
proves the reduction for every table and input.

* [Marker evolution](../../../Rule30/TwoProbeWallMarker.lean) and
  [path geometry](../../../Rule30/TwoProbeWall.lean)
* [Finite table and projection](../../../Rule30/TwoProbeWallControl.lean),
  [stopping times](../../../Rule30/TwoProbeWallPaths.lean)
* [First transfer](../../../Rule30/TwoProbeWallSend.lean),
  [return](../../../Rule30/TwoProbeWallReturn.lean) and
  [number encoding](../../../Rule30/TwoProbeWallNumber.lean)
* [Instruction invariant](../../../Rule30/TwoProbeWallCycle.lean)
  and [termination equivalence](../../../Rule30/TwoProbeWallExact.lean)

The [replay](bobbin_relay_two_probe_wall.py) walks every observation.
With initial counters (1,0), decrement X, increment Y, decrement Y
and halt, it visits N = 10, 35, 735 and 1715. The final visit comes
after 2782 moves. The replay is a check on this marker experiment.

```sh
lake build Rule30.TwoProbeWallFixed Rule30.TwoProbeWallMarker Rule30.TwoProbeWallPrism
python3 -m research.bobbin.relay.bobbin_relay_two_probe_wall
python3 -m unittest tests.python.bobbin.test_bobbin_relay_two_probe_wall
```
