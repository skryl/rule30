# Three rule cycles suffice on the canonical register

For p cyclic tag rules, run exactly **3p** deletion turns and release
the [whole-word permit](../permit/README.md) onto the period-101
background. A fixed 69,842-cell pattern at site −70,324 occurs if and
only if the source halts. Its only possible start tick is
69,537 × 3p + 965. A 69,475-sample word at site −850 gives the same
answer. The proof tests every possible start on an unrestricted orbit.

This holds for every program whose **entire source trajectory** fits
the [canonical register](../../../Rule30/HiddenTileHollyQueue.lean). Each queue
is empty or has one to three digits ending in one. A longer appendant
is allowed if it never gets issued. There is no claim for unrestricted
cyclic tag systems.

## Why exactly three cycles

Suppose the first empty queue comes after more than 3p turns. The
last rule used is ε, because a nonempty fitting queue must end in one.
Consider the three preceding visits to that same rule. The queues just
after those visits are nonempty, pairwise distinct and at most two
digits long. Repeated queues at equal phases would contradict the
first empty time. The three queues must therefore be 1, 01 and 11 in
some order.

Run the three histories in parallel up to the next use of ε. They
continue to be distinct and nonempty. For the same fixed permutation
of the three rows, the only fitting triples reachable in this way are

| First row | Second row | Third row |
| --- | --- | --- |
| 1 | 01 | 11 |
| 01 | 1 | 101 |
| 11 | 1 | 111 |

None of the three can go under ε to the original chronological triple
shifted one visit forward with an empty queue at the end. Lean checks
the finite cases and the [argument for arbitrary p](../../../Rule30/TagRelayStockBound.lean).
For [sharpness](../../../Rule30/TagRelayStockSharp.lean), start with 111 and use
p−1 copies of rule 1 followed by ε. Each traversal loses exactly one digit.

## What is physically common

The [finite compiler](../../../Rule30/TagRelayStock.lean) uses one western
period of 101 bits and a blank eastern period across all rule tables,
seeds and durations. For n returns it installs at most
10,817 + 709,278n cells between those periods. For fixed program and n,
only the eleven station sites 0 through 10 can vary with the initial
queue. The compiler receives the rules and a duration independent
of the outcome. It never starts by computing the source trajectory.

[Stock.fixed](../../../Rule30/TagRelayStockFixed.lean) allows n = 3p + r for
any nonnegative r. At tick 69,537k + 62,231 site 3379 is the actual
head for each turn k below n. It controls the entire appendant. The
short spatial and temporal [signals](../../../Rule30/TagRelayStockAlarm.lean)
mark precisely the empty returns from turn zero through turn n.
Only the terminal signal decides at the last return alone.

One [diagnostic](../../../Rule30/TagRelayStockEdit.lean) sets the permit on a
selected turn and resumes ordinary Rule 30. The same detector statements
give the revised finite trajectory through n whenever that trajectory
fits through n. A late edit may require more time to halt. The sharp
3p decision bound is for the unedited orbit.

The mixed program interface also accepts Toggle, ordinary Holly maps
and certified extensions. The [gate proofs](../../../Rule30/TagRelayStockGate.lean)
cover edits at either 3379 or Toggle's 1184. No new input is supplied
during an ordinary computation.

## Reproduction

```sh
make preload_fast orbit_fast
lake build Rule30.TagRelayStockFixed
python3 -m research tag_relay_stock --size 1 --full
python3 -m unittest discover -s tests -p test_tag_relay_stock.py -v
```

The [replay](tag_relay_stock.py) packs three copies of the table.
The default replay constructs the portion in the observation cone.
Use `--full` to construct and check the whole patch plus a western
period. The [tests](../../../tests/python/tag_relay/test_tag_relay_stock.py) include all tables
of up to three canonical rules on fitting runs, a complete patch,
and a one-cell edit on a reproducing queue. In that last test only
two sensor ticks change, at the second and third missing highs.
