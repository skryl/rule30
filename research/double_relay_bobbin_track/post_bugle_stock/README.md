# One western period for every flight and finite update script

A [Bugle flight](../post_bugle_flight/README.md) can use
a **single period-101 western background and blank eastern background**
for every positive distance K and every finite word s of KEEP and TOGGLE
instructions. A fixed test at column −884 reports the high values of
the updated gate, starting with the first update. It stays silent
forever after the last one. There are no matches during transport,
under a low gate, or at any other starting tick.

## What the column reports

The input code is `a b 1^(K−1) 0 s`. The five initial cells
`01a0b` start at site `160+K`. For fixed K and s, the four input choices
can differ only at these two data sites. The western control is
compiled from distance and instructions alone.

* At T = 64360 K, sites 160 through 164 contain `0110` followed by
  the computed bit `a AND b`.
* Each instruction lasts D = 138628 ticks. A zero preserves the bit,
  a one complements it. At tick `T+D(n+1)`, site 164 equals the initial
  AND combined by XOR with the first n+1 instruction bits.
* For every zero-based n below the length of s, a match starts at
  **T + D n + 482** exactly when this new bit is high. These are all
  matches. An empty script has none.

The test runs at every candidate start t. It requires highs at offsets
0, 64360 and 64361 and the [Apex Beacon](../../tag_relay_apex/beacon/README.md)
at offset 191329. The Beacon can use either 21 sampled bits or the
whole 5242-bit word. Its first sample follows the gate update by
53183 ticks. The final sample follows it by 58424 ticks. The first
three samples come from the preceding visit. The test itself never
uses a clock or a distance parameter.

As a causal check, complement just **site 164 at T + D m** for any m
from 0 through the length of s. This exchanges match and silence at
every n with `m ≤ n+1`, preserving all preceding decisions. The proof
covers windows crossing the edit and uses the same detector throughout.
No modification is needed in the ordinary execution.

The implementation appends one KEEP to expose the final updated bit,
then releases the gate to a displaced [Selvedge](../../tag_relay_apex/selvedge/README.md)
reader. Its displacement fixes the western phase. This trades indefinite
repetition for a finite script of arbitrary length on common backgrounds.
It does not provide a stream of independent arrivals.

## A shorter finite patch

Define the following numbers with integer arithmetic.

```
S = T + D (length(s) + 1) + 482
c = 27 (S + 12) mod 101
U = S + 16702 + 86 c
cost(U)  = 100 + 35 floor(U/6) + 24 (U mod 6)
extra(U) = cost(U) + ((24 U − cost(U)) mod 101)
M = 3966 + U + extra(U)
```

The patch extends from −M through 164+K inclusive. Its length is at
most `450521 K + 970396 length(s) + 1155015`. Here U and M have fixed
residues 25 and 46 modulo 101. At every j below −M the initial bit
is bit `(111+j) mod 101` of 863665196630573900275863889223, counting
from bit zero at the low end. At every j above 164+K it is zero.

The [six-step recovery lemma](../../../Rule30/DoubleRelayBobbinTrackPostBugleStockRecovery.lean)
works independently of the gate. In right-moving coordinates j, suppose
the row after t steps agrees with the 101-stock at every j below a.
The stock phase at the cutoff is `(95+a+11t) mod 101`. Moving the
cutoff west by at most 100 cells sets this phase to 2. Inverting one
step at a time gives the following cycle.

| Cutoff phase | Cells lost | Next phase |
| ---: | ---: | ---: |
| 2 | 4 | 88 |
| 88 | 3 | 74 |
| 74 | 8 | 55 |
| 55 | 5 | 39 |
| 39 | 9 | 19 |
| 19 | 6 | 2 |

For a loss d, the last d+2 known outputs force the same two
predecessor bits under all four possible eastern boundary pairs.
Left permutivity then recovers the entire half-line farther west.
Six steps lose 35 cells, and `6 × 11 + 35 = 101`, restoring the
phase. Fewer than six remaining steps use the existing 24-cell bound.
The proof gives `6 cost(t) ≤ 35 t + 1145`. Including the change of
coordinates, the guaranteed western margin grows as `41 U / 6 + O(1)`,
compared with the earlier `25 U + O(1)`.

## Verification

The Lean modules share the prefix
`Rule30/DoubleRelayBobbinTrackPostBugleStock`.
The gate namespace is `Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock`.
The recovery namespace is `Rule30.Rotor.Front.Pair.Compass.SixRecovery`.
Lean's `pack` takes the number of **extra** hops K−1. Python's
`pack` takes the positive hop count K.

| Modules | Results |
| --- | --- |
| Script, Detector | `reached`, `final`, `detected`, `raw` |
| Carrier, Report | `receipt`, `exactReport`, `gateBit`, `physical` |
| Phase, Recovery | `table`, `pull`, `six`, `recover`, `bound` |
| West, Input | `budget`, `west`, `difference`, `length`, `complete` |
| Switch, Edit | `switched`, `stamped`, `intervention` |

```sh
lake build Rule30.DoubleRelayBobbinTrackPostBugleStockEdit
make orbit_fast preload_fast
python3 -B -m research double_relay_bobbin_track_post_bugle_stock 11001
python3 -B -m research double_relay_bobbin_track_post_bugle_stock 11001 --edit 1
python3 -B -m research double_relay_bobbin_track_post_bugle_stock 1100 --full
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_track_post_bugle_stock.py
```

For `11001`, the ordinary KEEP and TOGGLE yield a single match at
64842. Editing the first updated bit exchanges the two decisions,
leaving a single match at 203470. Editing only the last update gives
both matches. The default replay truncates the initial row to the
observed cone and checks the column through two terminal stock
periods. Use `--full` to build the complete finite encoding and verify
101 more predecessor cells at its western edge. The full one-hop
KEEP example `1100` uses 2,464,915 patch cells and yields one match
at 64842. The infinite-time statement comes from Lean.
