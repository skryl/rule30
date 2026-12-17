# One generated bit selects a literal alarm input

A single physical bit decides which of two other cells matters for
a permanent halt signal. **Watch sites −14 through −9 for six zeros
on every ordinary Rule 30 tick.** All three sites have independent
one-cell sensitivity proofs. The detector needs no edits or schedule.

Choose bits a,b and any finite word w. On equal numbers of zeros
and ones the alarm eventually fires exactly when a is one.
Otherwise it fires exactly when b is one.

## Two runs

    python -m research compass_bell_crest_pivot 01 1 0 --all-flips
    python -m research compass_bell_crest_pivot 11 1 0 --all-flips

For both patches of 134,798 cells the same two cells hold the same
two operands at tick 32,470. The comparison changes the third cell.

| Input | Sites −28, −21, −9 | First six zeros |
|---|---|---|
| 01 | 000 | 32,492 |
| 11 | 001 | Never |

On separate diagnostic copies at that tick, complement just −28.
The first run is now silent forever and the second stays silent.
Instead complement just −21. The first run still reports, now at
32,488. The second run now reports at 32,494. Complementing only
−9 reverses which operand is effective. The first run becomes
silent and the second reports at 32,492.

## All combinations

For n = |w| put N = n² and T = 1258 + 7140N + 1326 floor(N/2).
The actual cells at T are

| Site | Value |
|---|---|
| −28 | 1−a |
| −21 | b |
| −9 | s, one for unequal counts and zero for equality |

The finite encoding uses an inverse timing stripe for a,b. Changing
an operand can affect many initial cells. At T the difference
has become **exactly one cell on the entire row**. The selector
is the incoming result. All eight choices of toggling a subset of
−28, −21, −9 at T give the same lookup rule with the indicated
bits complemented. Pivot.tests gives exact diagnostic dates.
For ordinary unmodified runs,

| a,b | s = 0 | s = 1 |
|---|---|---|
| 0,0 | Silent | Silent |
| 0,1 | Silent | T + 20 |
| 1,0 | T + 22 | Silent |
| 1,1 | T + 18 | T + 24 |

The unselected bit can affect the date of a positive report. It
cannot change whether the alarm occurs.

## Construction and limits

For each ordered pair of positions of w write the equality of their
bits on one [population block](../../hidden_tile/difference/README.md). The
installer uses individual comparisons and no global count. If p
and q are the counts, the resulting population is p² + q². It
reaches floor(N/2) exactly when p = q and otherwise exceeds it.

Before T the six-zero word is excluded in every idle piece and
at each joint, then in the incoming front. The kernel checks the
final test on all 235 seam prefixes and the idle case, also with
the selector flipped. On a miss the alternating stripe reaches
−14, protecting it forever with a one. Replay checks the finite
prefix and locked cells. Lean proves indefinite silence.

Import Rule30.CompassBellCrestPivotRise and use the namespace
Rule30.HiddenTile.Difference.Pivot. For the
[six-phase Rise grammar](../crest_rise/README.md) site −9 is
one exactly when the source eventually marks. This follows from
the classification of that grammar. It does not identify intermediate
cyclic tag states with these rows. The construction still uses one
prepared comparison.
