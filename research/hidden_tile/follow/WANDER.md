# A generated bit sets the speed of a register

A Rule 30 computation produces `d = NOT ((A OR B) AND C)`. The bit is at
site −503 on tick 1,909. The western half-line consists of one periodic
row, identical for all eight inputs. Its spatial period is 210,018.

On this rail one bare read inverts the value. It takes 871 ticks for a
one and 905 for a zero. A unary inversion then restores the original
value in 3,742 ticks. Every pair of operations consumes the same 6,177
initial sites. The cell carrying the computed value remains accessible
at every return, including arbitrarily late ones.

| d | Ticks per return | Physical sites west per return |
| --- | ---: | ---: |
| 1 | 4,613 | 1,564 |
| 0 | 4,647 | 1,530 |

A single diagnostic edit of the live cell on any return changes both
the stored value and every subsequent travel time. After n more
returns the altered and unaltered readings differ by 34 n ticks.

## Fixed observation sites

The fast route goes 70,380 sites in 45 returns. The slow route reaches
the same location in 46. Hence for every positive n one can watch
17 sites starting at `−503 − 70380 n` without tracking a moving register.
The first of the two [report words](PATH.md) carries d on its first cell.

| d | First report tick |
| --- | ---: |
| 1 | 1,909 + 207,585 n |
| 0 | 1,909 + 213,762 n |

At site −70,883 the AVX-512 replay first saw the respective words
at ticks 209,494 and 215,671. The proof covers every positive n.
These are separate fixed locations along a single passage. Neither
branch stalls or halts. The separation can grow without bound, while
the amount of stored information here remains one bit.

## Verification

* [Dynamics](../../../Rule30/HiddenFollowWander.lean) and
  [the periodic rail](../../../Rule30/HiddenFollowWanderSpeed.lean)
  prove the trajectory and the effect of a one-cell diagnostic edit.
* [Idle exclusion](../../../Rule30/HiddenFollowWanderDark.lean),
  [active plate bounds](../../../Rule30/HiddenFollowWanderGuard.lean)
  and [first report](../../../Rule30/HiddenFollowWanderStation.lean)
  handle arbitrary sequences of bare reads and unary instructions.
* [Common observation sites](../../../Rule30/HiddenFollowWanderWatch.lean)
  specializes the theorem to this infinite periodic rail.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_wander 000 6 --watch 1
python -m research.hidden_tile.follow.hidden_tile_follow_wander 111 6 --flip 3 --watch 1
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_wander*.py'
```

The `--watch` scan always uses the original orbit. The optional
`--flip` comparison changes the named tap just after its sample.
