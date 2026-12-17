# Insert a third bit without losing the computed pair

The [two-place queue](../march_duo/README.md) can now push both
generated operands into [three-place storage](../march_triple/README.md),
add a program bit, wait and return both operands through a reversible
gate. The returned pair supplies the next round. Repeating two
instructions visits all eight stored records on a single orbit.

## The two paths

Write x,y for the current pair, a for the installed bit and d for the
wait count. After two KEEP passes, a seven-tick rightward scan and
four further KEEP passes, the register holds **a, NOT y, NOT x**.
This occurs 163 ticks after the round begins, 102 sites west of its
origin. A pair of KEEP passes then preserves all three bits. Every
wait takes 52 ticks and moves 26 sites west.

At each storage boundary three cells ten ticks later expose a,
a XOR x XOR y and the complement of the operand selected by a.
These observations suffice to recover all three bits. The
[program theorem](../../../Rule30/MovingReelMarchPackProgram.lean)
identifies the sites in every round, including when x and y come
from earlier returns.

| Instruction | a | Read time | Returned pair | Round ticks | Westward travel |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 18 | x AND y, 0 | 259+52d | 131+26d |
| 1 | 1 | 18 | x NAND y, 1 | 259+52d | 131+26d |
| 2 | 0 | 24 | x, x XOR y | 291+52d | 142+26d |
| 3 | 1 | 24 | NOT (x XOR y), x | 291+52d | 145+26d |

The short path computes a XOR (x AND y) beside the installed bit.
The deep path retains both x and y. Each deep return is a
permutation of the four possible pairs. The input and output
operations accept arbitrary cells beyond their certified words
and restore the entire following western field.

The [insertion](../../../Rule30/MovingReelMarchPack.lean) uses a 31-cell pad
of `0x16c284a` or `0x3f9e84a` according to a. The two deep
[readers](../../../Rule30/MovingReelMarchPackRestore.lean) use respectively
12 cells of `0x85b` and 15 cells of `0x6820`, then four KEEP passes.
All words are low bit west. The [scan checker](../../../Rule30/MovingReelMarchRay.lean)
proves that the same read works for every generated pair.
[Transfer](../../../Rule30/MovingReelMarchPackRun.lean) and
[round](../../../Rule30/MovingReelMarchPackRound.lean) give the physical
schedule and the two output maps.

## Eight records on one orbit

Use the repeating program 23 with no extra waits. Starting from
01 the first eight stored triples are

```text
001 → 101 → 011 → 111 → 010 → 100 → 000 → 110 → 001 → …
```

Each pair of instructions takes x,y to NOT y,x. All four initial
pairs follow the cycle at different phases. One site of the
generated 50-cell record, at offset 45, is high exactly on 000.
At the beginning of storage in each odd round that site is always
low. In even rounds the [pulse theorem](../../../Rule30/MovingReelMarchPackClock.lean)
gives an exact physical observation for every n ≥ 0.

| Initial pair | Site −83−287n at tick 215+582n is high when |
| --- | --- |
| 00 | n mod 4 = 2 |
| 01 | n mod 4 = 3 |
| 10 | n mod 4 = 1 |
| 11 | n mod 4 = 0 |

This is a periodic clock at moving sites. The third operand and
the two read schedules are encoded in the initial western field.
The two carried bits are computed by the orbit. An unbounded
store and a release selected by generated instructions remain open.

## Installation and replay

The input bits start at sites 12 and 11. The first queue appears
at tick 52, site −26. Any [finite schedule](../../../Rule30/MovingReelMarchPackFinite.lean)
uses the same period-143 west and blank east. With total time T
and displacement D, sites −D−32T through 23 suffice. For an
[eventually periodic schedule](../../../Rule30/MovingReelMarchPackExterior.lean)
the west is eventually periodic with the same field for all inputs.

```sh
python3 -m research moving_reel_march_pack 23 01 --turns 8
python3 -m research moving_reel_march_pack 0123 11 --delays 1 2 0 3
python3 -m research moving_reel_march_pack 2 11 --full
python3 -m unittest discover -s tests -p 'test_moving_reel_march_pack.py'
```

The [replay](moving_reel_march_pack.py) checks the raw arm and
edge traces, stored words and read sites on ordinary orbits.
The [tests](../../../tests/python/moving_reel/test_moving_reel_march_pack.py) include all 16
instruction and pair combinations and all four pulse phases.
