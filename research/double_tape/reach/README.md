# A synchronized write below the branch target

The [two one-cell-separated rows](../branch/README.md) both start
with A = 3. Their B inputs are 1 and 3. Immediately after decrement,
B is zero on the first orbit and positive on the second.

The first six carry positions agree by the earlier proof. A packed
replay finds different seventh positions, selecting a hold or toggle
at the same physical site on the two orbits.

| Initial B | Carry rays 0 through 6 |
|----------:|------------------------|
| 1 | 189, 188, 186, 183, 182, 180, **170** |
| 3 | 189, 188, 186, 183, 182, 180, **177** |

Ray j is physical cell `t+j` at tick t. From **every starting tick**,
1,034,240 more ticks leave ray 177 unchanged on the first orbit and
complement it on the second. This is 64 operations or four blocks.
The [Lean theorem `synchronous`](../../../Rule30/DoubleTapeReach.lean) proves
this implication for any unequal pair of carry positions. The specific
seventh positions in this table come from the Python replay.

At the first post-decrement sample both values are one.
The following table shows the values at the common times
`16184 + 1034240 n`.

| n | Tick | Ray 177 for initial B=1 | Ray 177 for initial B=3 |
|--:|-----:|------------------------:|------------------------:|
| 0 | 16,184 | 1 | 1 |
| 1 | 1,050,424 | 1 | 0 |
| 2 | 2,084,664 | 1 | 1 |
| 3 | 3,118,904 | 1 | 0 |

At all those samples ray 182 is one versus zero and ray 180 is
zero in both. The only input change is at cell 184. The theorem
establishes the effect of that change on 177. It does not isolate
an exclusive path through 180.

## At arbitrary depth

[Theorem `synchronous`](../../../Rule30/DoubleTapeReach.lean) generalizes the
fixed-site effect to every index where the carry positions differ.
Whether they differ infinitely often for these two rows is open.

The same file proves a separate bound for every carry index
`k + 7` on the positive orbit, with two allowed starting phases.
Use the same clock as the table, and let j be that carry ray.

* In any `4 × 2^k` consecutive epochs there is a comparison of epoch n
  on the zero orbit against epoch n **or** epoch n+1 on the positive
  orbit. The two target bits at j agree.
* After advancing both samples by one epoch, the targets differ.
  The selected comparison recurs every `2^(190−j)` epochs.
* Both positive phases have identical upper states on every ray from
  180 upwards. The zero versus positive outcomes stay fixed.
  At launch all three candidate samples also agree on every ray
  below −2,100,850.

This second result uses timing. A one-epoch offset can itself change
a lower digit. The proof of `twoPhases` uses only the fact that the
positive trace complements after an even half-period. It also works
against an arbitrary Boolean reference trace. The stronger
one-cell-only intervention is the synchronized result above.

In the replay at index 7, j is 176 and a synchronous comparison
already works at n = 3. The two targets start at zero. The first
holds and the second toggles.

```sh
lake build Rule30.DoubleTapeReach
python3 -B -m research double_tape_reach --count 3
python3 -B -m research double_tape_reach --digit 7
python3 -B -m unittest discover -s tests -p 'test_double_tape_reach.py' -v
```

The two independently loadable arithmetic fields are still modulo
four. The unbounded carry effects do not provide two independently
addressable unbounded counters.
