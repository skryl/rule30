# Ten states return to four adjacent cells

The [sixteen-phase moving register](../holly_sixteen/README.md) can send [thirteen distinct timings](../holly_sixteen_pass/README.md) east. Ten now have a shared route home. The next state appears back at **sites 9, 10, 11 and 12 after 13,263 ticks**. The same physical control works for every input and the orbit continues without edits.

This is a fixed permutation of ten states. The [nine-state computer](../holly_nine_program/README.md) remains more programmable, since it supports every nine-state transition table. No unbounded queue or intrinsic cyclic tag halt signal follows from this ten-state permutation alone.

## From the register to the lane and back

| State | Moving phase | Sites 9 to 12 | Delay | Next state |
| --- | --- | --- | --- | --- |
| 0 | 15 | 0100 | 0 | 0 |
| 1 | 6 | 1000 | 2 | 9 |
| 2 | 14 | 0101 | 6 | 2 |
| 3 | 11 | 1110 | 8 | 3 |
| 4 | 4 | 1111 | 9 | 6 |
| 5 | 0 | 0001 | 10 | 1 |
| 6 | 2 | 1011 | 11 | 4 |
| 7 | 12 | 0111 | 13 | 8 |
| 8 | 1 | 0010 | 14 | 7 |
| 9 | 5 | 1100 | 15 | 5 |

Read the bits from left to right in site order. The table contains three fixed points, two swaps, and the three-cycle 1 → 9 → 5 → 1. Every state is distinguishable after every visit. All four cells return to their original reading after six visits.

1. The common launcher produces a 400-site pulse after 653 ticks.
2. The pulse enters a period-101 lane. The route has distance parameter 1,070. At tick 12,158 a 1,006-site receiver begins with the same western face in every case.
3. The receiver runs 804 ticks. All ten cases supply exactly the same two boundary traces during that interval. At tick 12,962 the 38-cell message begins at site 132.
4. The shared command 438662 takes 13 ticks and displaces the message six sites west. Eighteen common spins of 16 ticks each move it a further 126 sites west. At tick 13,263 the register begins again at site 0.

Any western continuation can follow the turn. The proof of infinite repetition constructs the initial supply by a finite calculation for each site. [The exterior theorem](../holly_sixteen_west/README.md) shows that this supply has an eventually periodic tail shared by all ten states.

## A stationary sensor

[Lean verifies](../../../Rule30/HiddenTileHollySixteenTenEcho.lean) that all nine nonzero states have identical 13,263-bit traces at site −749. State 0 stays at 0 and misses a single high at tick 1,343. The theorem compares **every tick** across arbitrarily many turns. These runs start either inside or outside state 0. The [countdown instruction](../holly_sixteen_count/README.md) replaces this permutation with a transition that can enter 0 during execution.

## Verification

The receiver has a [finite chart](../../../Rule30/HiddenTileHollySixteenTenChart.lean), a [boundary certificate](../../../Rule30/HiddenTileHollySixteenTenBoundary.lean), an [extraction proof](../../../Rule30/HiddenTileHollySixteenTenReceive.lean) and a [placement theorem](../../../Rule30/HiddenTileHollySixteenTenInstall.lean). The [variable-width spin proof](../../../Rule30/HiddenTileHollySixteenRoute.lean) supports the [landing](../../../Rule30/HiddenTileHollySixteenTenLand.lean). The [one-turn theorem](../../../Rule30/HiddenTileHollySixteenTenReturn.lean) and [infinite repetition theorem](../../../Rule30/HiddenTileHollySixteenTenRun.lean) give the fixed positions and the ten-state permutation.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_sixteen_ten --turns 3
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen_ten.py
```

The replay checks every delay up to the chosen arrival, the entire received message, the returning codeword and the four adjacent tap sites. All samples belong to one unmodified Rule 30 orbit per input.
