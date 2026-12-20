# A blank and a second word fail at every fixed clock

Let a Rule 30 row have a first high cell, with all zeros to its west.
Everything to its east is arbitrary. Fix any nonzero word w of length
m ≥ 2. Mark the ticks at which the whole row can be divided into
copies of w and the m-bit blank. **Choose the grid alignment afresh
at each tick.**

[Theorem gaps](../../../Rule30/BlankCodeGaps.lean) says that the gaps
between marks tend to infinity. For any L, once we are far enough
into the run, two marked ticks must be more than L ticks apart.
This statement allows finitely many marks. It also allows infinitely
many increasingly sparse marks.

The result applies to just one orbit, even if the allowed sequences
of words on it are restricted. In particular a single copy of w on
a blank line cannot yield valid rows at every p ticks, for any
positive p, even after a startup delay. No choice of motion of the
block boundaries fixes this. The result does not require that the
same logical rule be used at successive readings.

This strengthens the [matching-clock proof](BLANK_PAIR.md) in several
directions. That proof also identifies four candidate logical updates
and gives an eight-input test for recovering a failed triple.

## Why a bit must change next to a high

Read column j at physical site j−t on tick t. Its update is

    z[j,t+1] = z[j−2,t] XOR (z[j−1,t] OR z[j,t]).

The edge now stays fixed at a column b. Compare the moving row at t
to the one at t+h for some fixed positive h. Equal prefixes stay equal,
so their first difference can only stay in place or move to the east.

1. **It cannot escape to infinity.** A prefix of length
   2^(2h) + 2h starting at b cannot repeat under the h-tick update.
   If it did, two identical windows of length 2h would occur inside.
   Given such a window, the repeated output at its last position
   uniquely recovers the preceding bit, because the westernmost input
   of an h-tick cone enters by XOR. Matching windows could thus be
   extended backward, all the way into the blank half-line. That
   would equate the first high with a zero to its west.
   [Proof](../../../Rule30/BlankCodeEdge.lean)
2. **It eventually stays at a fixed column j.** The first discrepancy
   has an upper bound and never retreats. Column j−1 must then remain
   low, since a high there would erase the discrepancy at the next
   tick. The value in column j differs from its value h ticks later,
   so it eventually goes high. As j−1 stays low, the rule at j+1
   becomes OR with column j. From that high onward j+1 stays high.
   [Proof](../../../Rule30/BlankCodeClock.lean)

The two late rows therefore have a first difference immediately
followed by a common high. With 0 and 1 standing for actual cells,
a possible pair of local patterns is

    column       j−1  j  j+1
    tick t        0   0   1
    tick t+h      0   1   1

## Why the two words cannot do this

If both rows have valid tilings, the same leftmost high fixes the
grid alignment in the moving frame. At the first difference one row
has a blank block and the other has w. If the difference lies inside
the block, the next cell in the blank block is low. If it is at the
last cell, w has zeros at all earlier positions. Then both types of
block start low, so the next cell is again low. Both cases contradict
the common high. [Alignment proof](../../../Rule30/BlankCodeAlign.lean)

This excludes each fixed positive time gap h at all sufficiently late
ticks. Taking a common cutoff for h from 1 through L gives the theorem.

## Scope

The observation concerns **whole rows** with an actual westernmost
high. It does not exclude a limited observation window, periodic
material extending infinitely far west, additional symbols or sparse
readings. A proof of Turing universality can use other encodings.
