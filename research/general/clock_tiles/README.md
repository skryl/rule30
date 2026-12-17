# Period-17 gates and a delayed NAND link

[Read all sixteen gates](https://rule30.computer/#circuits?demo=programs&mode=tiles&word=7&state=3)

Three layouts use a family of patterns repeating after 17 ticks in
coordinates moving one cell right per tick. The array returns intact,
the compact cascade has two stages, and the longer link can carry a
literal result for an arbitrary number of steps. A separate
[feedback construction](../../forward/overview/README.md) handles unbounded instruction lists.

## Simultaneous gates

Choose two input bits independently at every tile of a bi-infinite
row. Each tile is 232 sites. At tick t = 17n + 6 read the following
offsets from site 232i + t for tile i. Truth-table bit `2*x+y` gives
the answer for the two input bits x and y.

| Truth table | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | a | b | c | d | e | f |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Offset | 0 | 83 | 200 | 80 | 77 | 42 | 192 | 82 | 84 | 76 | 41 | 189 | 78 | 198 | 73 | 1 |

NAND, NOR and AND occupy three neighboring sites. One tick later
Rule 30 combines them to give OR at moving offset 82. Flipping the
NAND at tick t changes this OR and all later NAND readings on that
ray, provided the right suffix is kept. At tick 17n the entire
unedited row is the original row translated by 17n.

[ClockTiles.lean](../../../Rule30/ClockTiles.lean) proves the tile only uses
constant cells, literals and complements. All input choices share
the first 34 sites, closing the 17-tick cone across every join.
`parallel`, `collision`, `restored` and `reused` cover all tiles
and all cycles. Fixing the same input pair outside a finite set of
tiles gives fixed periodic backgrounds.

## A compact two-gate patch

Place the 137 cells of `clock_tiles.patch(x,y,c)` starting at site
zero, low bit first. The inputs have disjoint masks. At tick 85 the
24 sites from 85 through 108 contain only the result z = NAND(x,y),
the third input c, and redundancy. The raw result is site 104.
At tick 101 site 101 holds NAND(z,c). The backup field can take
either of its allowed values independently of z. Keeping that field
fixed and changing the raw bit alone gives the corresponding gate
answer. [TileCascade.lean](../../../Rule30/TileCascade.lean) leaves both
exteriors unconstrained.

## Set the delay

Use `nand_link.encode(x,y,c,n)` to form a longer patch starting at
site zero. It contains a 15-cell receiver, n identical 272-cell
spacers and a 182-cell sender, in that order. Input c is just site
3. The first sender input x is just site 151 + 272n. The other
sender input has a disjoint mask.

For each k from 0 through n, the raw bit at tick 136 + 221k and
site 151 + 272n − 51k is z = NAND(x,y). Its next two sites are
`01`. The second NAND uses only `z01` from that signal and the
receiver carrying c. It reports NAND(z,c) at tick and site
150 + 221n. At n = 0 the report follows the first sample by 14 ticks.

[NandLink.lean](../../../Rule30/NandLink.lean) proves both `sample` and
`delayed` for every n. If the entire left half-line is filled
with spacers, `forever` gives the first result at every later
sample. The speed is −51/221 = −3/13. Both layouts allow any right
continuation. These links use [prefix certificates](../../../Rule30/Stride.lean)
whose correctness is independent of that continuation.

## A limit on variable-length tiles

[Renewal.wire](../../../Rule30/Renewal.lean) concerns any two noncommuting
words of unequal length. Allow every concatenation in arbitrary
order and all rows locally approximated by such concatenations.
If one fixed duration maps this entire domain into itself, the
physical action must translate each original cell one site right
per tick of that duration. The result requires neither supplied
word boundaries nor unique decoding of the infinite row. The two
word lists in the proof run from physical right to left.

The argument rotates the words to put a differing bit at the right
boundary. At a point where the possible output parsings are fewest,
a free choice of the next input bit forces every surviving output
parser back to a word boundary. Otherwise one choice would eliminate
a parser. Left permutivity preserves the distinction between the two
choices. Unequal word lengths then force the shorter output choice
on the shorter input, and hence both choices agree with the input.

This excludes internal rewriting by a fixed-duration update on this
whole two-word domain. A reader colliding with an incoming word
stream can leave the domain, as the packet examples do.

## Run the checks

```sh
python3 -m research clock_tiles
python3 -m research nand_link
python3 -m unittest discover -s tests -p 'test_clock_tiles.py' -v
lake build Rule30.ClockTiles Rule30.TileCascade Rule30.NandLink Rule30.Renewal
```
