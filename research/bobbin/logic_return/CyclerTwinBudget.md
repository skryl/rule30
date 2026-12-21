# The first register can hide at most eight extra cells

[Front.limited](../../../Rule30/BobbinLogicReturnCyclerTwinBudget.lean)
is a size-independent necessary condition for every table passing the
five-rule [Twin certificate](CyclerTwin.md). It applies to the mandatory
stopped cycle. `Front.moving` gives the same result for a live blank
writer moving steadily right. The proof uses Lean throughout.

Consider the normalized layout with both registers empty. At the first
register cut, before the middle control, count the matching population
cells already present in the controllers on either side.

* For the head phase let f count trailing staircase cells in the front
  and h count leading staircase cells in the remainder. The labels
  count by twos modulo five, aligned at phase 4. The suffix ends in
  `…02413` and the prefix begins `02413…`.
* For the take phase let g and z count the corresponding zeros.
  A zero is a high with command residue zero.

The certificate forces

```text
f ≤ 6       h ≤ 2       g + z ≤ f + h ≤ 8
```

The controller lengths themselves remain unbounded. These counts limit
how much apparent population can be attributed to ambiguous cuts.

## Why the bounds hold

[The alignment invariant](../../../Rule30/BobbinLogicReturnCyclerTwinSpan.lean)
shows that moving an allowed cut through its matching cells preserves the
sum of the two counts. [The frame equations](../../../Rule30/BobbinLogicReturnCyclerTwinFrame.lean)
then compare that sum before and after an operation, even when the two
individual cuts fail to return literally.

A take turns each matching zero into an active staircase cell. A push
on the empty western stack converts each complete group of 25 extra
cells at either cut into 625 zeros. This push deposits one new cell.
[The two lower bounds](../../../Rule30/BobbinLogicReturnCyclerTwinLower.lean)
therefore give

```text
g + z ≤ f + h
625 (⌊f / 25⌋ + ⌊h / 25⌋) ≤ g + z + 1
```

Each quotient must be zero, since the two remainders together are at
most 48. Now [two partial groups](../../../Rule30/BobbinLogicReturnCyclerTwinEdges.lean)
tighten the bound. On digit 2, just seven cells `1302413` at the left
cut would emit 625 zeros. On digit 1, just three extra cells to its
right would complete `0241` and also emit 625 zeros. Even the larger
of those two deposits adds only 51 cells to a possible 48. Both
events are impossible.

```sh
lake build Rule30.BobbinLogicReturnCyclerTwinBudget
```

This limit complements the [single-front test](CyclerTwinFold.md).
It supplies no regenerating controller. The finite observation theorem
for the five-rule source still requires a horizon, and transferring an
unbounded construction to Rule 30 would require further work.
