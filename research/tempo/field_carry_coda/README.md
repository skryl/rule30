# Fixed exteriors for the paired tag conversion

Coda installs Duet between one period-101 western word and a blank
eastern exterior. These words stay fixed for all finite inputs.
The literal SparseTag tape, including an empty tape, is converted
to a productive Chime input by the same independent serialization
of positive and negative sign counts as in Duet.

Let m be the number of digit pairs and d any nonnegative margin.
The stationary Queue carries out turns 0 through 6m+d inclusive.
Every turn reads both actual Chime heads. Turn 6m is the first
turn of the repeating suffix. The final result enters the period-101
stock. The proof covers the entire infinite observation history,
including the transition to stock.

## Five raw samples for a marked onset

Read site −8720 on every tick. Write R(t) for the raw bit and
P = 149221. With all the listed samples available, report exactly when

* R(t) and R(t−793) are both zero.
* R(t−793−P), R(t−2P) and R(t−1096) are all one.

These are the Ping onset samples with one extra guard. In a live
turn the bits 793 and 1096 ticks before the report are opposite.
Their separation is three periods of the exit stock, so they must
agree once both samples lie there.

`Coda.pings` gives the exact set of onsets through the final pair.
`Coda.correct` and `Coda.converted` identify eventual reporting with
a mark of either source. `Coda.nonregular` is the nonregularity theorem
for literal input tapes.

## Every digit comparison

Use Duet's five-bit comparison and also require R(t−793) and
R(t−1096) to disagree. The resulting seven-bit test reports exactly
the differing digits at their original times on the uncut orbit.
Either diagnostic tap edit of any comparison flips precisely that
one alarm in the infinite history. All later stationary pairs
through the last one still run with their changed selectors.

The finite patch uses at most 73190 + 1044547(24n+6+d) cells on a
literal input of length n. The stationary paired operation lasts
for the chosen margin. This construction alone does not keep
the stationary Queue returning indefinitely.

## Replay

Run `python -m research compass_bell_crest_tempo_field_carry_coda 0001`.
Add `--edit 1 0 1` for an intervention or `--extra 3` for three
additional returns. The default compiles the complete past of all
sampled cells and checks more than one additional turn of stock.
Use `--full` to construct the entire aligned finite patch. Try the
empty input first, as running with all cells can be expensive.
