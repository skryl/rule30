# A moving register with 32 phases

One finite patch on a fixed four-site periodic western background
advances by one phase every two ticks. The observation point moves
one site west at each turn. The eastern background can be blank.
The proof allows every eastern continuation. The number of turns
is unrestricted and the number of stored states is finite.

| Patch width | Period in turns | Reading or control |
| ---: | ---: | --- |
| 32 | 16 | Opposite phases differ at one of two adjacent cells |
| 341 | 16 | Four raw sites show the phase in binary |
| 5,067 | 16 | Three raw sites control a second register |
| 5,069 | 32 | The two added cells hold a bit, and 17 eastern cells distinguish all phases |

The [16-phase proof](../../../Rule30/ComplexityStrideSixteen.lean)
locates the four binary digits at offsets 338, 331, 266 and 16,
from least to most significant. The site at offset i on turn t
is u − t − i at tick 2t. The [32-phase proof](../../../Rule30/ComplexityStrideWide.lean)
gives an external phase reader. A reader distinguishing phases
does not by itself implement a branch or a halt signal.

## One bit drives another

Read the easternmost three bits of the 5,067-cell clock as b, c, d
and encode them by b + 2c + 4d. Its sequence over sixteen turns is

```
7 3 4 3 2 3 2 3 7 7 2 3 2 3 2 7
```

Place two cells directly to the east. On even turns these cells
encode a bit v as (1,v), on odd turns as (v,0), in east-to-west
order. When d equals the equality test of b and c on even turns
and b = c = 1 on odd turns, [the local rule](../../../Rule30/ComplexityStrideTwin.lean)
gives the next encoding of v XOR d. No reset or edit is made.

[The autonomous drive theorem](../../../Rule30/ComplexityStrideDrive.lean)
proves that the western clock evolves independently of the added pair,
that these guards always hold and that d is the repeating word
0x8305 read low bit first. Its five pulses flip v over one clock
period. Each of the two initial values is allowed. Repeating this
doubling at arbitrary scales would need a suitable new drive sequence
at the output. This construction proves one doubling.

## Search by time columns

In [the moving frame](../../../Rule30/ComplexityStride.lean) write
a,b,c,d,e for five consecutive current bits from east to west.
The [two-tick update](../../../Rule30/ComplexityStridePacked.lean)
for b at its new position is

```
b' = e XOR ((b OR a) AND [c = d]).
```

At the first site b = 1 or c ≠ d makes the update independent of a.
The western continuation repeats 0010, starting immediately beyond
the patch and read westward. The theorem checks that this supply
repeats on every turn in the moving frame.

With period p, each letter becomes a p-bit temporal column.
Rotate b to get b' and solve for e. The first three shielded
columns thus determine all columns to the west. The
[reverse search](stride_search.cpp) starts at the supply, enumerates
admissible preceding columns and groups time rotations. It reported
12,344 period-eight phase states through width 900 and 61,696
period-sixteen phase states through the same width. The latter search
still had a frontier. These counts are search results. The physical
proofs check the selected examples directly in Lean.

```sh
g++ -O3 -march=native -std=c++20 research/general/complexity/stride_search.cpp -o /tmp/stride
/tmp/stride 8 900
/tmp/stride 16 5067 --emit > /tmp/stride16
grep '^5067 6256769844117220267$' /tmp/stride16
make orbit_fast
python -m research.general.complexity.stride --turns 0 1 8 16 31 32 16385
python -m unittest tests.python.general.test_complexity_stride
lake build Rule30.ComplexityStrideDrive Rule30.ComplexityStrideSixteen
```

[The replay](stride.py) recovers every bit from the time columns and
compares complete moving patches plus twelve sites of periodic supply
with the accelerated Rule 30 evolution. The simulation is a check
on coordinates and encodings. The Lean induction covers all turns.

## Finite commands and independent input cells

[The script theorem](../../../Rule30/ComplexityStrideScript.lean)
installs any sequence of n three-bit commands from {1, 2, 3, 4, 5, 7}.
Three initial cells per command suffice. It solves the update above
for each successive column. A cell at offset i in the initial command
field uses only commands through index ⌊i/3⌋. The proof covers arbitrary
material beyond that finite field on both sides.

[Choose 7 for a pulse](../../../Rule30/ComplexityStrideParity.lean)
and alternate 1 and 3 for no pulse, according to the turn number.
With two extra cells the stored bit then gives the running parity
after every command on one orbit. The two possible initial bits
differ at just one raw cell and share the same command field.

There is an exact [two-command positive encoding](../../../Rule30/ComplexityStridePins.lean).
Write the eight cells in east-to-west order as

```
1 v 1 x x 0 x y
```

At tick 2 the pair is (v XOR x, 0), one site farther west.
At tick 4 it is (1, v XOR x XOR y), two sites farther west.
To extend this particular encoding to three commands the next cell
would be x OR (NOT y). Thus linear physical size alone does not make
the encoding a projection. The construction does not give L-hardness.

```sh
python -m research.general.complexity.stride_script 1100100110 --backend avx512
python -m unittest tests.python.general.test_complexity_stride_script
lake build Rule30.ComplexityStridePins
```
