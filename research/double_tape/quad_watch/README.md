# Repeated marked four-state transitions at one stationary pattern

A fixed word of 3,332 cells at sites −3332 through −1 observes a
live four-state register. Choose any transformation of the four
states at each round, which input state to test and whether to
enable that test. The register returns to its usual interface after
each report, miss or disabled test. The detector runs on every tick.

Each round takes 9,990 ticks. At tick `9990*i` the physical register
holds the input label of round i. The only possible report in that
round is at `9990*i + 3330`, exactly when the enabled test matches.
This uses one autonomous Rule 30 orbit. It requires no editing or
stopping on a hit.

## Infinite wheel

Use 0 → 1 → 2 → 3 → 0 with label 0 enabled at every round. Flip
just site −2 in the initial row to change the starting state from
0 to 3. The initial encoding has a finite patch between fixed periodic
exteriors. Here are both complete report sets, for every k ≥ 0.

| Initial state | All report ticks |
|---|---|
| 0 | 3330 + 39960k |
| 3 | 13320 + 39960k |

[WatchPeriod](../../../Rule30/DoubleTapeQuadWatchPeriod.lean) gives a finite
encoding for each ultimately periodic control stream and proves both
sets for the wheel. General infinite streams also have an exact orbit
but their western input need not be ultimately periodic. The effective
bound on the eventual period can be huge. The Python replay constructs
just the prefix needed for the chosen light cone.

## What the detector sees

Every four-state table takes 3,330 ticks. Its 3,330 cells immediately
west of site −2 identify that table, independently of what follows.
No other table can have the same cells. In fact, replacing the
eastern input with each of the four possible labels would then force
identical outputs for each label by causality.

The detector matches the identity table followed by bits 01 at sites
−2 and −1. The latter identify launch label 0. A marked operation
uses three consecutive tables.

1. Send the selected label to 0 by a permutation.
2. Execute the identity to enable a test, or reverse the labels to
   disable it.
3. Undo both changes and perform the specified transformation.

The first and last tables always differ from the identity. Two
permutations are available at step one, so the compiler can avoid
an identity at step three even if the desired action is a permutation.

To exclude accidental matches, [Watch](../../../Rule30/DoubleTapeQuadWatch.lean)
uses the period-101 background and the advancing marker in a
four-state return. At offset 572 all four labels give a common
boundary. Two such boundaries require a gap divisible by 101.
An advancing marker excludes each positive multiple in the available
region, including two near contacts verified by local certificates.
[WatchGap](../../../Rule30/DoubleTapeQuadWatchGap.lean) turns this into a
1,745-tick exclusion interval for table entrances. This exceeds half
the 3,330-tick separation, so every possible intervening tick is
covered by one of the adjacent genuine entrances.

[WatchEdge](../../../Rule30/DoubleTapeQuadWatchEdge.lean) allows a different
marked subset at every step. It spends four three-table rounds per
step, tests the four possible inputs and applies the actual update
once. This allows reporting, for example, exactly the transitions
where a chosen Boolean function of the state rises. The construction
provides a recurrent control and observer. Independent rewritable
unbounded counters are still required for universality.

## Checks

```sh
lake build Rule30.DoubleTapeQuadWatchPeriod
make preload_fast
python -m research double_tape_quad_watch 5
python -m research double_tape_quad_watch 5 --state 3
python -m unittest discover -s tests -p test_double_tape_quad_watch.py
```

The tests cover all 2,048 combinations of transformation, target and
enable. Physical replays compare the raw register at every table
boundary and the fixed detector at every intermediate tick.
