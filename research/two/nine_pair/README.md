# Two live trits on one 559-tick clock

A [nine-state Rule 30 packet](../nine/README.md) holds X and Y, each in
{0,1,2}. All thirteen operations below have both orientations. Each
uses **43 turns**, advancing 559 ticks and moving the packet 258 sites
west. Every output is ready for the next operation at that same phase.
The [Lean arithmetic proof](../../../Rule30/TwoNineArithmetic.lean) checks all
234 cases, including the precise key sequence and the cost.

[Port.enter](../../../Rule30/TwoNinePort.lean) accepts two ordinary binary bits
per trit. Put the bits of X at offsets 2 and 5, and Y at offsets 7 and
4, least significant first. All other bits of the first 35 cells come
from 4936. The common loader 332238, 288470, 288470 takes 39 ticks and
moves the origin 18 sites west. Starting directly with a packet skips
the loader. The label for X + 3Y is selected from
`[4, 6, 0, 5, 3, 1, 8, 2, 7]`. After n operations following the loader,
read the four offsets 4, 5, 8, 9 at tick 39 + 559n from origin
−18 − 258n. [Port.observe](../../../Rule30/TwoNinePortRun.lean) proves that
reading along the moving trajectory.

## Operations

Let A denote the selected register and B the other. The Python call
`keys(op, y=False)` selects X. Passing `y=True` selects Y. Additions
to a single register wrap modulo three. For the carry instructions,
write S for the ordinary integer sum.

| Operation | New selected A | New other B |
| --- | --- | --- |
| idle | A | B |
| inc | A + 1 | B |
| sub | A − 1 modulo 3 | B |
| dec | max(0, A − 1) | B |
| branch | max(0, A − 1) | B + 1 if A was zero, else B |
| move | max(0, A − 1) | B + 1 if A was positive, else B |
| ifZero | A | B + 1 if A = 0, else B |
| ifNonzero | A | B + 1 if A ≠ 0, else B |
| carry | S mod 3 for S = A + B | ⌊S/3⌋ |
| carryOne | S mod 3 for S = A + B + 1 | ⌊S/3⌋ |
| swap | B | A |
| packed | A + 1 | B + 1 if A = 2, else B |
| fill | A | A |

Repeated `move` transfers one unit at a time until the source is zero
and then leaves the pair unchanged. For example, with X selected,
(2,0) goes to (1,1), then (0,2), then (0,2). On that same final pair
a `branch` operation increments Y, giving (0,0). The choice depends
on the current packet. The installed instructions contain no sequence
of register values or branch outcomes.

These operations are shorter than the general nine-label compiler.
Their scripts can be found by meeting two finite searches. Starting at
identity, append keys while tracking the nine current images and elapsed
turns. From the desired table, remove a possible last key by enumerating
its preimages at each label. Matching the intermediate table gives a
script. Only the resulting witnesses enter the proof. This demonstrates
reusable bounded arithmetic. Unbounded two-counter simulation remains open.

## Replay

```sh
lake build Rule30.TwoNineArithmetic
python3 -m unittest discover -s tests -p 'test_two_nine_pair.py'
```

The tests check the raw packet update on all 234 cases and the exact
agreement of the Python and Lean script tables. With the fast helpers
present they also follow every initial pair through repeated transfers
and mixed operations on single Rule 30 trajectories.
