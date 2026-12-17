# Eight generated triples and all 256 stationary decisions

Each input bit travels on a fixed set of wires. Choose any Boolean
function of three inputs. For every N ≥ 6 a Rule 30 row first shows
01 on sites 0 and 1 at **169+70N** if the function is true. Otherwise
it never shows 01 there. The detector watches every tick starting at
zero. Changing the function leaves the entire positive half of the
initial row unchanged.

## Physical input

On the [period-15 background](../seven_edge/README.md), overwrite
the 23 sites starting at 15N+1, low bit first. Start with 0x6596a4.
A true input toggles the following sites within the patch.

| Input | Mask | Copies |
|---|---|---:|
| a | 0x100400 | 2 |
| b | 0x0c0285 | 6 |
| c | 0x42c10a | 7 |

The masks are disjoint. Each variable site holds just one bit or its
complement. There are no products or lookup tables of the data in
the initial row. On the unprepared background the first arrivals
are all distinct. The index in this table is a+2b+4c.

| Index | Natural first tick minus 70N | Generated triple |
|---:|---:|:---:|
| 0 | 161 | 100 |
| 1 | 154 | 110 |
| 2 | 175 | 101 |
| 3 | 189 | 000 |
| 4 | 231 | 111 |
| 5 | 168 | 001 |
| 6 | 182 | 010 |
| 7 | 203 | 011 |

## Repeated computation

At **129+70n** for every 6 ≤ n ≤ N, read the three sites

```
15(N−n)+17, 15(N−n)+18, 15(N−n)+21.
```

These actual cells hold the triple above, with the leftmost bit
equal to the complement of majority. All eight triples occur.
Every 70 ticks the triple reappears 15 cells farther left. The
transmission uses copies of one background period. The initial
data patch stays 23 sites long for all distances.

The [fixed cyclic tag scanner](../seven_anchor/README.md)
executes all 3(N−5) choices in the displayed order, after the
original binary tape has been consumed and before any mark.
Each is an active head one. Its phase is 201 for a zero and 216
for a one, with appendant lengths 3384 and 4230 respectively.

## Stationary selector

The left rail follows the background for 129+70N ticks and then
plays 40 pulses, chosen once from the truth table alone. A zero
result enters a permanently silent state. The same cyclic tag
program marks exactly on positive inputs and stays running without
a mark on negative inputs. The two exterior periods and the
detector are independent of both the selector and the input.

`Octo.every` permits every predicate of the three raw inputs.
`Octo.generatedChoice` permits every predicate of the three
generated choices. The latter uses the exact correspondence in
the table. The triples repeat unchanged. This result gives an
arbitrarily long finite chain of generated choices and a single
terminal decision. It leaves open whether the choices can be
updated independently each round. The cyclic tag program is a
specific scanner for the physical dynamics.

## Replay

```sh
python -m research compass_bell_aperture_seven_octo 10
python -m research compass_bell_aperture_seven_octo 10 --gate 0x69
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_octo.py'
```

The tests include 2048 programmed runs and long transmissions.
The replay checks a finite time window. The proofs in
`Rule30/CompassBellApertureSevenOctoControl.lean` and its imports
cover every N ≥ 6, all intermediate choices, exact first reports
and permanent silence.
