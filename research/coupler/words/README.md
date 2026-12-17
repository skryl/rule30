# The exact language of a pair of Rule 30 columns

Read two adjacent sites for `n` consecutive ordinary ticks.
Record 0 for `1*`, 1 for `01`, and 2 for `00`. No restriction
on the initial row is needed.

## Generate every possible trace

Start with the three one-symbol words. For each word in the
current set, apply [the ternary rule](../dual/README.md) to its
adjacent pairs. Append one of the following endings, using the
last symbol **before** the application. Collect all results.

| Last symbol | Endings |
|---|---|
| 0 | 00, 02, 10, 11 |
| 1 | 00, 02, 20, 21 |
| 2 | 00, 01, 20, 22 |

[Grammar](../../../Rule30/CouplerDualGrammar.lean) proves that this gives
exactly the words of length one greater that can occur physically.
The counts at lengths one through eight are 3, 8, 20, 50, 124,
302, 729 and 1,741. [The tests](../../../tests/python/coupler/test_coupler_words.py)
compare all these sets with the full binary light cones.

The constructive direction starts with a physical row realizing
the previous word at sites `a+1,a+2`. To produce a length-`n+1`
output at `a,a+1`, the [splice proof](../../../Rule30/CouplerDualSplice.lean)
chooses just the initial sites `a−n+1` and `a−n`.
The first selects the western bit at tick `n−1` and thereby the
eastern bit at tick `n`. The second selects the western bit at
tick `n`. Both choices leave the earlier output intact.

## How far back to search

At any length `n ≥ 4`, a word is physically possible exactly if
it has a depth-`n−3` preimage under the ternary rule. In that case
it has preimages at every depth. [Words](../../../Rule30/CouplerDualWords.lean)
checks all four-symbol outputs at depth one. Each additional
application increases the guaranteed physical length by one.

Depth one already gives an extra word at length five.
The only immediate predecessor of `10001` is `001200`.
Its middle `12` has no predecessor.

## Waiting without a prescribed background

Any occurrence of the first `n` symbols of the repeating target
`11020200111` forces the preceding `n−1` sites of the initial row
to agree with Flare. [Rim](../../../Rule30/CouplerDualRim.lean) proves that
an infinite occurrence anywhere forces the full western Flare
half and arms a permanently quiet Wicket after eleven ticks.
Conversely, every ready gate that stays quiet prints the target.

Whether the target is possible at all lengths remains open. The
generation rule gives a finite test at each length. Its four
endings are choices of *initial* data in a construction. The
running automaton receives no external input.

```sh
lake build Rule30.CouplerDualGrammar
python3 -m unittest discover -s tests -p test_coupler_words.py
```
