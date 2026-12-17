# One moving halt pulse on a row with periodic tails

For every finite two-counter table and starting configuration,
[the input row](../../../Rule30/TwoReachSparseRun.lean) is computable cell by
cell without a supplied horizon. It has a finite middle, the same
period-12,238 left exterior for all inputs, and a blank right exterior.
At **every ordinary Rule 30 tick** t, read the following word starting
at site −4 − ⌊6t/13⌋.

    100101001101

If the source never halts, the word never appears at this moving site.
If the source halts, it appears **exactly once**, in the interval for
the first halted state. [The Lean proof](../../../Rule30/TwoReachSparseAlarm.lean)
covers the entire future on the same orbit.

Two qualifications are essential. The detector moves. And the proof
of a finite patch gives no computable endpoint as a function of the
source input. A routine returning any one initial cell cannot tell
us when to stop writing the row. This leaves both requirements of the
[fixed detector and effective finite encoder](../../two/counter/README.md) open.

## What goes into a stage

For stage h, take the [first-HALT candidates](../first/README.md)
of depth h and keep only those consistent with the two initial
registers. This filter sees the starting label and both operands.
It sees **no instruction from the given program**. A candidate
checks its own proposed instruction flags, register thresholds and
final HALT flag with [two turns per query](../../two/five_maps/README.md). The
time to enumerate candidates is separate from the physical running
time. The program's actual flag values enter only the test commands.

Five repetitions of command 140453 complete every stage, including
an empty stage. They rotate the packet back to its starting state.
The next stage begins immediately. All stages are present implicitly
in the same row. The nearest 95 control cells per stage are fixed by
that prefix alone, so for a site −j it suffices to generate ⌈j/95⌉
stages, independent of all later queries.

## Why the patch is finite

With M labels, there are P = (2M² + 2M + 1)^M possible tables. Each
surviving candidate is a first-halt path for some table on the actual
operands. Two different such paths cannot correspond to the same
table. By [Resident.batch_bound and last_depth](../../../Rule30/TwoReachDwellCount.lean),
across **all** stages there are at most P candidates and eventually
every stage is empty. The date of the last candidate can depend on
first halts of other programs with the same label count.

The [rotation background](../../../Rule30/TwoFeedbackFiveDwell.lean) absorbs
an arbitrary number of empty stages exactly. Prepending N turns
affects at most the first 939 + 211N western sites of that profile.
Consequently a common finite radius exists for all tables with a
given starting label and operands. The finite witness is used in
the proof only. [The related permutation construction](../dwell/README.md)
uses a common command schedule for all dimensions and illustrates
why obtaining an effective radius is a separate problem.

## Why finding the seam would decide halting

[The finite cutoff argument](../../../Rule30/TwoReachSparseCut.lean) starts
at a supplied radius r, interpreted as a stage index. From stage a,
jump to a + 939 + 211N where N is the number of turns in the first a
stages. Among the first P+1 such intervals one must be empty. Across
that gap the finite prefix followed by rotations stays unchanged.
The longer prefix fixes enough initial cells to cover both r and the
whole inverse influence of the shorter one. The exact infinite-run
row therefore equals the shorter prefix followed by rotations.

[after_cut, check_iff and encoded_check](../../../Rule30/TwoReachSparseBound.lean)
show that the rotation continuation can never produce a further hit.
This gives a terminating Boolean decision procedure given r. In fact
**any** Encoding producing this same row would suffice. Beyond both
seams, its left period agrees with the rotation background. Translate
an arbitrary site beyond its seam and the 873-cell transient by a
common multiple of the two periods to prove agreement all the way
back to that site. This supplies the required r even if the encoder
uses a different period or phase.

Thus an effective finite encoder for these precise rows on arbitrary
programs would decide two-counter halting. The Lean theorem is this
reduction. It does not assert impossibility for another implementation.

## The detector and the physical time bound

The word occupies the last four command bits and all eight packet
bits. It recognizes state 4 and a true terminal test at the start
of the first successful transition. The [overlap check](../../../Rule30/TwoFiveLatchMarker.lean)
excludes every intervening tick, including rotations through state 4.
[Tracks.join](../../../Rule30/TwoFiveLatchOnce.lean) preserves the exact
single-pulse law under concatenation. [Five idle turns](../../../Rule30/TwoFiveLatchRotation.lean)
are silent for every incoming state.

If the first halt is at step H, the only hit occurs at t satisfying

    65H ≤ t < 65(H+1) + 26(2M+5)P.

The coefficient of H is independent of the number of labels. The
additive constant counts at most 2M+5 queries per surviving path.
Neither this bound nor a long stretch of idle turns certifies that
all future candidates have been generated.

The main theorems are in `Rule30.Two.Reach.Fast.Sparse`.

| Theorem | Guarantee |
|---|---|
| [correct, result, duration](../../../Rule30/TwoReachSparse.lean) | Filtering preserves the answer, and the schedule is independent of the actual table. |
| [segment, settled, finite_patch](../../../Rule30/TwoReachSparseRun.lean) | Finite dependence per input site, exact periodic tail after the last candidate, common existential patch size. |
| [bounded, exactly, unique, halts, linear, report](../../../Rule30/TwoReachSparseAlarm.lean) | Every tick, including all ticks after a hit, on one orbit. |

## Reproduce

```sh
lake build Rule30.TwoReachSparseAlarm
python3 -m research two_reach_sparse 1 6
python3 -m research two_reach_sparse 5 8
python3 -m unittest discover -s tests -p test_two_reach_sparse.py
```

The two-label example decrements X until zero, then branches to HALT.
With Y=0, X=1 produces one hit at tick 520, site −244. With X=5
the pulse is at tick 780, site −364. Cutting the latter input after
four stages and appending rotations would miss that hit. With Y=2,
even though the table does not inspect Y, a different possible table
contributes a candidate at depth 3. The hit for X=5 moves to tick 910.
The tests compare the twelve physical sites with ordinary source
stepping for all 169 two-label tables through three stages, and
include a full finite-patch replay with both periodic exteriors.
