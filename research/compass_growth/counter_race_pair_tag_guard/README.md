# First empty at a fixed station after a generated-bit change

The [PairTag](../counter_race_pair_tag/README.md) program uses the
ordinary cyclic tag table **(1, ε, 11)**. Its five-site empty test works
on the original inputs but can report too soon after a diagnostic
change to a generated bit. A single test of **nine fixed sites** now
covers the original runs and both interventions in either permitted
combination. It reports on the first empty command itself.

At every Rule 30 tick, starting at zero, accept the first row with
any of the following patterns. Read sites from west to east.

| Fixed sites | Pattern | Extra condition on the same row |
|---|---|---|
| 6 through 10 | 11100 | site −1 high |
| 6 through 10 | 00111 | site 4 high |
| 2 through 4 | 101 | none |

The detector receives no time, command phase, input length, or flag
saying whether an edit occurred. It has no memory. The assertion
concerns its **first** hit, with no claim about subsequent rows.

## From a terminating write to a repeating write and back

Start with 26(n+1) copies of 010, followed by 0, 1 or 11. Use exactly
the same [common encoding](../counter_race_pair_tag/README.md#installation).
Write T = 286(n+1)+9. These dates specify the experiments, with no
edits in the first three rows of the table.

| Original suffix | Diagnostic changes on separate copies | First hit |
|---|---|---|
| 0 | none | T+1 |
| 1 | none | T+2 |
| 11 | none | never |
| 1 | at T raise site 10 or site 11 | never |
| 11 | at U = T+11j+1 raise site 9 | U+10 |
| 1 | insert at T and then change site 9 at U | U+10 |

The first edit adds an older item before the first write without
altering the head at 8. The second edit changes a **generated one**
stored in complemented form at 9 to a generated zero. At U the
active queue changes from 11 to 10. Its older head is unchanged.
One tick later phase 2 reads the new zero at 8 and omits the pair
append. Nine ticks later the queue is empty.

For n = 0, j = 2 the second edit is at 318. The earlier five-site
test fires at 322 while the new test stays dark through 327.
The first empty command and the new hit are at 328. This holds
whether the starting suffix was 11 or a singleton with the
diagnostic insertion at 295.

## Why the extra conditions suffice

On the original prefix and recurring control the western sites
cannot form 101. The ordinary empty signatures satisfy their extra
conditions at the original dates. The proof checks the altered
branch using its exact post-edit interface. At U the three cells
8 to 10 are 010 and all cells through 7 have a known periodic
phase. **Everything east of 10 may be arbitrary.** The proof
tracks every possible five-bit prefix at a boundary moving west
one cell every two ticks. Until U+10 the first three cells of
each possible five-site signature and the extra conditions
exclude every hit. At U+10 all remaining prefixes force 101 at
2 through 4. This argument works after any number of live laps.

The combined trial has two explicit diagnostic changes. The
unedited simulation remains a single Rule 30 orbit. In particular
the test does not supply input to the rewrite. The live queue
still has capacity two after its approach. These experiments give
no way to store an arbitrary number of independent pending items.

## Verification

```sh
lake build Rule30.CompassGrowthCounterRacePairTagGuardResult
python3 -m research compass_growth_counter_race_pair_tag_guard 0 11 --erase 2
python3 -m research compass_growth_counter_race_pair_tag_guard 0 1 --insert 10 --erase 2
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_guard.py'
```

The replay records all ticks of an exact Rule 30 cone before the
separate source check. Infinite silence and arbitrary lap counts
are Lean theorems in
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag.Guard`.

| Module | Results |
|---|---|
| [Guard](../../../Rule30/CompassGrowthCounterRacePairTagGuard.lean) | `short`, `cold`, `live` certify the original three inputs |
| [GuardWave](../../../Rule30/CompassGrowthCounterRacePairTagGuardWave.lean) | `erased` certifies all right tails at a changed marker |
| [GuardResult](../../../Rule30/CompassGrowthCounterRacePairTagGuardResult.lean) | `ordinary`, `inserted`, `Returning.lap`, `Returning.erase`, `after_laps` include the entire history from tick zero |
