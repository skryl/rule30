# A half-adder followed by a conditional transfer

A single pulse brings a hidden label a through an arbitrary number
of [period-17 triples](../overview/README.md). At a fixed location it meets
a second label b. Two adjacent Rule 30 cells give their binary sum.
Twelve ticks later the generated sum helps select a new bit d. Nine
more ticks combine d with a third, independently stored label c.

[Phase.compute](../../../Rule30/HiddenTileAdderCode.lean) proves the half-adder
for every carrier length. [Cascade.transport](../../../Rule30/HiddenTileCascadeCode.lean)
proves the extended circuit with the third label, including the effect
of intervening separately at the sum and at d. All ordinary trajectories
use only the installed row.

## Physical layout

Set m = n+2 and T = 68m. Both tails have period 26. Use zero tiles
throughout, with a tile boundary at 10m−8. Set the launch cell at
10m+3 to one. At each of the following pairs, choose 10 for an input
zero or 01 for an input one.

| Label | Initial sites in increasing order |
| --- | --- |
| a | 10m−10, 10m−9 |
| b | −68m−10, −68m−9 |
| c | −68m−36, −68m−35 |

Omit c for the half-adder alone. The two encodings use 78m+52 and
78m+78 cells respectively, including the default zero tiles. The patch
size, launch cell, padding and locations are independent of all labels.

| Tick | Sites | Values in increasing site order |
| --- | --- | --- |
| 68k, 1 ≤ k ≤ m | 10(m−k)−3 | a |
| T+9 | 0, 1, 2 | b, a, a |
| T+10 | 0, 1 | NOR(a,b), XOR(a,b) |
| T+11 | 0, 1 | AND(a,b), XOR(a,b) |
| T+23 | −2 | d = (NOT a) AND b |
| T+32 | −4 | d AND (NOT c) |

The [phase proof](../../../Rule30/HiddenTilePhase.lean) shows that the two
pulses present the same idle interface to b until contact. At contact
their four incoming bits in increasing site order are 0011 and 1100.
The two adjacent cells then compute the [half-adder](../../../Rule30/HiddenTileAdder.lean).
The [three-label proof](../../../Rule30/HiddenTileThree.lean) checks the incoming
prefix for the next calculation. Two [small certificates](../../../Rule30/HiddenTileCascade.lean)
cover 488 prefix records including the diagnostic variants.

## Physical dependence

Each diagnostic starts a separate evolution. All other cells of the
row at the intervention tick have their ordinary values.

* Replacing the sum at T+10 by s makes the carry at T+11 equal
  (a OR b) AND (NOT s).
* Replacing the sum at T+11 by s makes the cell at T+23 equal
  (NOT a) AND b AND s. Its output at T+32 is further gated by NOT c.
  Suppressing the generated sum therefore suppresses both later ones
  on input 010.
* Setting d to one at T+23 makes the output at T+32 equal NOT c for
  all a and b. On inputs with d originally zero this enables the
  transfer of an independent label.

These are fixed-site readings at specified ticks. The construction
has finite depth after the arbitrary transit. It leaves rearming the
same gate, writing a fresh queue entry and recognizing an unknown
first marked visit open.

~~~sh
lake build Rule30.HiddenTileCascadeCode
make orbit_fast
python3 -m unittest discover -s tests -p test_hidden_tile_adder.py
python3 -m research hidden_tile_adder --triples 3 --scalar
python3 -m research hidden_tile_adder --triples 1000
~~~

The [runner](hidden_tile_adder.py) replays full cones for all four
pairs and all eight triples. The scalar option compares ordinary
readings with three-neighbor updates on unpacked cells. At m = 1,000
the ordinary AVX-512 runs returned 00, 01, 01, 10 at tick 68,011 and
a single high output among the eight triples, on 010 at tick 68,032.
