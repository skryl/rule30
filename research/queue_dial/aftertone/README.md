# Opposite trains at the same Flare phase

[Quadrant](../quadrant/README.md) gives arbitrarily long trains of
head readings at phase 92 inside real Penta commands. On a nonterminating
computation all genuine report trains are low. **Each sufficiently late
one has a high copy inside the very same command.** The copy has identical
spacing and angle. It occurs in ordinary evolution without cell edits.

[Aftertone](../../../Rule30/QueueDialAftertoneResult.lean) proves this for
every fixed positive modulus M and every fixed finite lookback h.
The offset can preserve the following observations simultaneously at
all contacts in a train.

* The ordinary tick and the absolute position modulo M.
* The entire moving region strictly east of the report ray, starting
  h ticks before each contact and continuing forever.

Any test of those observations which authorizes the genuine low train
necessarily authorizes the high copy. Requiring a long run of highs
at the right spacing cannot repair such authorization. This statement
allows tests of arbitrarily wide eastern windows. It leaves open a
receiver using a physical state west of the ray, an independent opening
signal or information beyond the fixed clock residues.

## Where the copy comes from

Write n for the binary command number, j = 3n, P for the moving period
and d for the odd part of M. Use the following delay and move the
sample position east by the same number of cells.

```
S = 143 · d · P · 2^(j+1)
```

The tap has rank j+1. An odd number of its half-turns
[complements](../../../Rule30/QueueDialAftertoneTwin.lean) the entire trace and
preserves every site strictly east of it in moving coordinates, from
tick one onward. The factor 143 keeps the angular phase. For n ≥ M
the delay is also a multiple of M. For n ≥ h the lookback reaches
only positive ticks.

The [window estimate](../../../Rule30/QueueDialAftertoneWindow.lean) covers
every shifted reading, including the last of the 8ⁿ samples. The
quadratic timing leaves room for both trains before the next launch.
For Penta report index r the binary command n satisfies n ≥ r, so
r ≥ max(M,h) suffices.

## Independent check

```sh
lake build Rule30.QueueDialAftertoneResult
python3 -m research queue_dial_aftertone
python3 -m unittest discover -s tests -p test_queue_dial_aftertone.py
```

The reduced test uses a one-rule table that writes zero when it sees
a one. Its generated low train has eight readings. For M = 48 a
shift of 109,824 ticks makes all eight high. AVX-512 also compares
three earlier slices per contact. All 32 pairs of 128-cell windows
differ only on their first cell. As in the Quadrant check, complete
periods of the moving suffix are skipped before the first sample.
