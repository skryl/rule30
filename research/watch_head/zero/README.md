# A zero test that preserves every unread cell

A Rule 30 gate accepts an enable bit D, a target bit A and an arbitrary
finite field X. When D is one and **all of X is zero**, it toggles A.
Otherwise A is unchanged. A separate word U of any length survives the
operation on the same set of right-moving rays. Both the target and
the field may vary independently of U and D.

A finite chain puts the next operation in U. The written target
**is** the physical enable of that next operation, and the whole
unread part of the chain returns in the same representation. No
external cell changes, truncations or computed instruction values
are needed. The chain runs again after a simultaneous return of the
finite right suffix on blank backgrounds.

## Two writes on one pulse

```sh
make orbit_fast
python3 -m research watch_head_zero 00 10
python3 -m research watch_head_zero 01 10
python3 -m research watch_head_zero 00 --rounds 10
python3 -m research watch_head_zero 0000000 --reserve 101
```

Each argument gives a target bit then the bits of a field, in increasing
site order. The first two runs initialize D to one at site 68. Only
site 6 changes between them. The two fields have one bit each.

| Observation | `00 10` | `01 10` |
| --- | ---: | ---: |
| Tick 0, sites 4, 6 | 0, 0 | 0, 1 |
| Tick 32, sites 32 through 35 | 1000 | 1000 |
| Tick 32, site 36 | 1 | 0 |
| Tick 34, site 34 | 0 | 1 |

At tick 32 the first target at site 36 is exactly the enable for
the second gate. The second gate sees its original target, guard,
field and padding at sites 32 through 35. The single-gate example
returns in eight ticks. The last example checks a six-bit field
while keeping three other cells on their rays.

## Encoding and proof

Ray i denotes site i + t at tick t. Let j be the length of U.
Lay out the initial row starting at site zero as

```text
U  A  0  X  zeros  D
   j               j + 2T
```

Put n = j + 2 + length(X) and T = 2 · 2^max(0,n−3). The width depends
only on lengths. To encode a chain, start with the last gate and
work backwards, using the prepared suffix of instructions as U.
Include D only once, after preparing the first gate.

1. In a reference row retain the first n sites and clear everything
   farther right. In right-moving coordinates each bit updates by XOR
   with the OR of its next two neighbors. The last three active
   positions return in two ticks. Every extra position needs at most
   a doubling. At tick T all nonnegative reference rays are restored.
2. No site in U can yet depend on D or any higher cell. Consequently
   the whole of U is present at tick T on rays 0 through j−1.
3. The target on ray j has D at the extreme right of its light cone.
   If X is zero, the two ends travel through zeros. The target
   becomes A XOR D. If D is zero it always remains A.
4. Suppose D changes the answer. It must affect each previous point
   along that extreme path. The central input of Rule 30 at each
   such step must be zero, since a one would mask a difference
   arriving from the right. At the end the next reference cell is
   also zero, the restored guard. Given these two zeros, the local
   rule forces the previous two reference cells on and immediately
   to the right of the path to be zero. Repeating back to the start
   shows that the reference tail to the right of the answer is blank.
   Since it returned in full, X was zero.

This argument works regardless of the cells beyond the finite gate.
To run the chain repeatedly, put blank tails on the initial row. Let
N be its encoded length including D. Every 2 · 2^max(0,N−3) ticks,
the whole nonnegative part returns in right-moving coordinates. The
same statements apply from every such tick.

## What still needs work

The finite list and fields are prepared in advance. The cost can grow
as a tower of exponentials in the number of gates. Repetition restores
the **original** inputs, so this does not give a persistent replacement
of an arbitrary record between rounds. A controller choosing fields of
an expanding store and recovering their updated contents remains open.

Import `Rule30.WatchHeadChain`. In `Rule30.HeadBoundary`, see
[`clear`, `exposed`, `toggle` and `returns`](../../../Rule30/WatchHeadBoundary.lean),
[`Gate.kept` and `Gate.written`](../../../Rule30/WatchHeadZero.lean), and
[`transfer`, `recurring` and `settled`](../../../Rule30/WatchHeadChain.lean).
The [replay](watch_head_zero.py) uses the independent light-cone
runner. [Tests](../../../tests/python/watch_head/test_watch_head_zero.py) cover all 32 two-gate
inputs in the layout above and all six-bit fields with a three-bit
unread prefix, both target values and both enables. The infinite and
arbitrary-width claims use the Lean proofs.
