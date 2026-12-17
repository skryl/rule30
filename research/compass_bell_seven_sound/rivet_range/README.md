# How far can a Rivet clock repeat?

A live [Rivet receiver](../rivet_free/README.md)
can accept any initial row beyond site 1. Consider only those
inputs on which the clock never breaks. Can the receiver be
continued to the east as an arbitrarily long strip of repeating
stations on the same clock?

**A common temporal period cannot work all the way to the east.**
In fact, a finite movie of just two adjacent sites is enough to
distinguish positions and clock phases. This conclusion applies
even when the movies come from different live inputs.

## A two-cell observation

Choose an upper bound B on a nonnegative address. Start at any
tick s. Record the two sites at b and b+1 for B+6515 consecutive
ticks, with 0 ≤ b ≤ B. [Lean proves](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeRangePhase.lean)
that the samples determine **b and s modulo 26**, where only the
time is taken modulo 26. No input tape is needed for this inference.

The [diagnostic](rivet_range.py) uses a growing window and external
calculation. It does not participate in the local alarm at −3, −2
and 0. It assumes the run stays live. A successful reconstruction
does not certify that the clock will keep running.

Here is why the window is sufficient.

1. The temporal traces of the two cells at −4045 and −6489 differ
   exactly when the tick is 15 modulo 26. At every site strictly
   west of −4045 the trace agrees with the trace 2444 sites farther
   west on every tick. This [last discrepancy](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeRange.lean)
   is independent of eastern data on a live run.
2. With the current and next center and the current right cell,
   Rule 30 gives the current left cell by XOR. Each step west uses
   up one tick of the movie. At distance B+6489 at least 26 samples
   remain.
3. Compare columns 2444 apart over their first 26 ticks. The
   farthest differing pair has its western member at distance
   b+6489. Its single differing tick gives the phase. A farther
   address would force this pair to agree, a contradiction.

## Temporal periods

Suppose the pair b, b+1 repeats every p ticks from some time onward.
The phase result forces p to be a multiple of 26. Taking the
inverse step propagates that same repetition to every adjacent
pair between 0 and b. The p ticks in a pair admit at most
2^(2p) possible words. Equal words at two different positions
would repeat forever, contradicting the finite movie result.
Thus [b < 2^(2p)](../../../Rule30/CompassBellApertureSevenSoundPortRivetFreeRangeBound.lean).
The transient before repetition can be arbitrarily long.

A separate [exhaustive C++ search](../../../native/rivet_range.cpp) sharpens
the bound for p = 26. It starts with the known columns −1 and 0.
For adjacent temporal words L, C, R, write next(C) for C read
one tick later. Then

```
C OR R = L XOR next(C)
```

When C is low this fixes R, and when C is high the right side
must be high. A high R also forces its own next value to be the
complement of C, whatever lies beyond it. These constraints leave
only a set of optional nonadjacent highs. The search tries every
choice, checks the resulting columns and continues east.

The search counts 3,624,248 partial extensions in all. Eighty
survive through site 113 and none reach site 114. Thus there
cannot be an eventually 26-periodic pair starting at 113 or
farther on a live run. Surviving prefixes need not have an infinite
continuation. This sharper cutoff is computational evidence,
separate from the general Lean bound.

The obstruction concerns adjacent cells on this receiver. It leaves
open moving signals, nonperiodic supplies, increasing periods and
one-time releases after arbitrarily many successful contacts.

## Reproduce

```sh
lake build Rule30.CompassBellApertureSevenSoundPortRivetFreeRangePhase
make orbit_fast
python3 -m research rivet_range 165 907 224 --mute
python3 -m unittest discover -s tests -p test_rivet_range.py -v
```

The replay recovers address 165 and starting phase 23 from 6739
samples. The tests include all 26 phases and the complete search.
