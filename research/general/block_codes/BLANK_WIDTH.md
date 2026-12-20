# The shortest two-word description of a Rule 30 row

Take an entire row, including the blank cells on both sides. Choose
a block width m ≥ 2 and try to write the row using just a blank block
and one other m-bit word. There is no fixed origin for the grid. The
word, width and offset can all change from one tick to the next.

**For Rule 30 starting from a single high, the shortest possible width
at every positive tick t is exactly 2t + 1.** In other words, the
nonblank tile has to contain the whole triangle at that height. There
is no shorter encoding even at a specially chosen, isolated tick.
[Lean proof for all t](../../../Rule30/BlankCodeSeed.lean)

```text
tick     occupied interval    minimum width
  1           111                   3
  2          11001                  5
  3         1101111                 7
  4        110010001                9
  5       11011110111              11
```

The restriction m ≥ 2 excludes the trivial code with words 0 and 1.
At tick zero the minimum under that restriction is two.

What if the gaps between copies can have any length? The
[irregular version](COPIES.md) admits exactly two early exceptions
from one starting high, at ticks 3 and 7.

## General statements

* Let an arbitrary nonempty finite seed have span B, measured from
  the first high to the last, including both. Once **2t > B + 30**,
  the minimum width is exactly **B + 2t**. The only possible tiling
  has one nonblank block. Every width at least that large works by
  padding with zeros. The time bound suffices and may be conservative.
  [Whole.optimal and Whole.isolated](../../../Rule30/BlankCodeOptimum.lean)
* Even with infinitely many highs to the east, any row with a
  westernmost high eventually loses **all** such tilings of bounded
  width. For every maximum width M, only finitely many ticks admit
  even one choice of width from 2 to M, word and alignment.
  [disappear](../../../Rule30/BlankCodeFinite.lean)
* For support that stays finite or stays unbounded to the east, at
  t ≥ 14 a legal tile needs width at least 2t − 15. If an infinite
  eastern tail ever dies, restart the bound at that transition. A
  finite row stays finite, so at most one restart is needed.

## See the minimum without assuming a lower bound

```sh
make orbit_fast
python -m research.general.block_codes.width 1 --ticks 1 2 3 4 5 15 16 256
python -m research.general.block_codes.width 1010101 --ticks 0 1 2 19
python -m unittest tests.python.general.test_block_width
```

The [replay](width.py) asks the native runner for the actual rows
and tries increasing widths. It treats the final partial word as
padded by zeros. This matters at tick 15, when width 29 almost
works if the observation stops at the last high. The second copy
of the word would require a high at offset 32, outside the occupied
interval. The first example needs a 513-bit tile by tick 256. The
second starts with four copies of 10 on a blank line. At tick 19
the entire 45-site span must fit in a single tile.

## Why the width must grow

**Align on the first high.** Any leading zeros in the nonblank word
can move to its end without changing the row. Each nonblank block
then starts with a high and is an exact copy of the first block.
[Normalization](../../../Rule30/BlankCodeLayout.lean)

**Read a marker.** From tick eight onward the left edge begins with
11001000 or 11011110. Either pattern beginning at i forces sites
i−1 and i to be low one tick earlier. In particular, at width eight
or greater every nonblank word begins with a copy of this marker.
The [marker calculation](../../../Rule30/CenterEdge.lean) checks all
possible next bits. At widths two through seven the first thirteen
sites alone rule out a tiling from tick fourteen on.
[Small widths](../../../Rule30/BlankCodeSmall.lean)

**Undo one tick.** The previous bit on the left is uniquely
determined by an output bit and the other two previous bits. Invert
right to left from a pair of known zeros. A blank run gives another
pair of zeros at its western end. Every nonblank tile has the same
previous word, shifted one site east, ending with two zeros. A final
blank half-line supplies the last pair whenever the previous row was
finite. With infinitely many nonblank tiles there is always another
marker to the east. The entire previous row therefore has the same
sequence of empty and occupied blocks.
[Local inverse](../../../Rule30/BlankCodeInvert.lean) and
[the whole row](../../../Rule30/BlankCodePast.lean)

**Count the lost cells.** Relative to the first high the last high
in that first word advances two places on each forward step. Pulling
a tiling back to tick eight, then counting forward, puts that high at
offset at least 2(t−8). Thus the occupied part of every nonblank tile
has length at least 2t−15. [Spread proof](../../../Rule30/BlankCodeSize.lean)

**Compare the two ends.** Two occupied blocks need total span at
least 4t−30. The actual span is B+2t. For 2t > B+30 the two blocks
cannot fit. For B=1 this argument covers every tick from 16 onward.
The proof kernel checks the sixteen earlier ticks directly.
[Span and padding](../../../Rule30/BlankCodeSpan.lean)

## Why this matters for simulation

This obstruction concerns even one prepared orbit and requires no
logical update rule. It strengthens the [gap theorem](BLANK_GAPS.md)
and applies even if the proposed simulation waits arbitrarily long
between successive readings. It also rules out a blank and one
other word as a closed alphabet on any fixed clock.

The conditions matter. A nonblank periodic western background, a
bounded observation window, multiple representatives for a symbol,
a larger alphabet or overlapping readouts can change the problem.
The theorem leaves Rule 30 Turing universality open.


## Connections to earlier work

* The first eight bits and the inverse scan are established tools.
  See [bair82 and collaborators](https://github.com/WolframInstitute/Rule30PrizeKit/pull/583)
  for the finite marker tables, and Trevor Cappallo’s
  [Lemma 11.1](https://hexagonmath.org/pdf/2612.01802v2) for the
  absence of eventually periodic right tails in limits at the edge.
  A sequence of blank and nonblank words can itself be aperiodic.
* [Cappallo’s white-block theorem](https://github.com/WolframInstitute/Rule30PrizeKit/pull/724)
  concerns every concatenation of a dictionary and closure under
  a common clock. The width result above needs just one row.
  [His two-snapshot theorem](https://github.com/WolframInstitute/Rule30PrizeKit/pull/762)
  uses a finite disturbance of a repeating 0001 background.
* [Rowland](https://doi.org/10.25088/complexsystems.16.3.239)
  studies local recurrence and [Gravner and Griffeath](https://doi.org/10.1016/j.tcs.2012.08.028)
  study edge dynamics and replication. Local recurrence is compatible
  with a lower bound on the width of exact whole-line tiles.
