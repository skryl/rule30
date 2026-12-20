# A running NAND register

The compiler installs two independent trigger masks `f,g`, one initial bit
`a` and a stream `v` of operand plates. The first index `k` where both masks
are one starts the register. If the masks are disjoint, the plates run
their 34-tick idle cycle forever in the right-moving frame.

On a start, two header commands `0,!a` set the register to `a`.
For each zero-based instruction `n` let

```
t = 9766 + 3060 k + 1854 n
i = 5659 + 3060 k − 618 n
```

| Physical time | Site | Raw cell |
| --- | --- | --- |
| t | i | current register P |
| t + 905 | i − 305 | operand Q = v[n] |
| t + 1854 | i − 618 | NAND(P,Q) |

The third cell is the next instruction's first cell. All instructions
are on the same ordinary Rule 30 orbit. The compiler sets up the masks
and operand plates independently. The replay computes the sample positions
from `k` after installing the row.

Each plate spans 2,472 rays and shifts the idle clock by 16 ticks.
A finite operand prefix followed by a repeating word of length m uses
a western period of 2,472 × 17 × m sites. The eastern period is 390
sites for the replay's zero-pair tail. The default repeating operand 1
keeps inverting the register.

## Scope and proof

This is a one-bit accumulator with a fresh read-only operand each step.
The operation set here is reset to one or invert. Arbitrary fanout,
rewritable unbounded storage and a fixed-column halt detector remain open
for this route.

* [The stream proof](../../../Rule30/HiddenFollowNandLine.lean) gives
  `Nand.trace` for every step, `Nand.resting` for the disjoint case and
  `Running.force` for a diagnostic experiment. Assigning just the live
  operand cell after 905 ticks makes the register use that replacement
  value and leaves the remaining stream ready.
* [Single step](../../../Rule30/HiddenFollowNand.lean) and its
  [finite certificate](../../../Rule30/HiddenFollowNandCheck.lean) cover
  both register inputs, both plate encodings and either value at the
  live operand. The checker tracks all 256 possible eight-bit edge
  words with [a verified transition](../../../Rule30/HiddenFollowEightMatrix.lean).
* [Native replay tests](../../../tests/python/hidden_tile/test_hidden_tile_follow_nand.py)
  check ordinary evolution, interventions and idle storage.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_nand 101 011 0 1001110 --extra 7
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_nand.py'
```

The first command samples `011101010101010` at the register and
`10011101111111` at the operand pin. An optional `--flip 5` toggles
the sixth operand after sampling and tests causality on that altered run.
