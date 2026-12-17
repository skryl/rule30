# Fixed periodic exteriors for three returns

The [moving register](../holly_sixteen/README.md), [stationary permutation](../holly_sixteen_ten/README.md), and [stationary countdown](../holly_sixteen_count/README.md) each admit fixed periodic exteriors shared by their inputs. In all three encodings the right exterior is zero. The control supply on the left depends on the machine. Changing the input requires only a finite patch.

| Machine | Western period | Register behavior |
| --- | --- | --- |
| Moving spin | 59,859 cells, explicit | 16 phases, shifts 7 sites west in 16 ticks |
| Stationary permutation | Existence and a finite bound | 10 states return every 13,263 ticks |
| Stationary countdown | Existence and a finite bound | Same period, missing-high detector at −749 |

For the moving spin the patch occupies sites −696 through 37. Only the 38 register cells may vary with the input. The western period and the 696 prefix sites are identical for all sixteen cases. At the two stationary machines the bound on the prefix length plus the period is `13263 + 2^26526`. The proof does not compute the actual stationary periods.

## Why periodicity follows

Each return restores the entire western supply up to the register edge. In coordinates moving one cell east per tick, a 16-tick spin shifts the alignment by 23, and a stationary visit shifts it by 13,263. For either alignment, Rule 30 lets us solve for the westernmost input bit knowing its next `2t` neighbors and the corresponding output bit at tick `t`. The return identifies that output bit with one of the neighbors. Repeating this calculation to the west is a deterministic process on finitely many bit windows. A repeated window forces the same period forever.

[SixteenPeriod](../../../Rule30/HiddenTileHollySixteenPeriod.lean) applies this argument and constructs the finite-patch encodings. In particular, `Count.alarmOnExteriors` gives the countdown alarm equivalence on fixed exteriors for all ten states. The input selector for that theorem uses word length modulo ten. This is still a finite-state computation.

## The explicit moving period

[SixteenWest](../../../Rule30/HiddenTileHollySixteenWest.lean) verifies a packed segment in a single 16-tick calculation. It proves that this segment agrees with the required western supply. The 32-bit windows starting 696 and 60,555 sites into the outward sequence match. Left permutivity then extends their difference of 59,859 sites to the entire remaining tail.

```sh
make orbit_fast
python -m research hidden_tile_holly_sixteen_west --phase 12 --steps 2800
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen_west.py
```

The replay reconstructs the western bits from the local recurrence and uses the same 734-cell patch and periodic exterior regardless of the requested number of spins. The test compares those bits with the packed Lean certificate. It also checks 2,800 spins, enough for the register to consume more than one western period.
