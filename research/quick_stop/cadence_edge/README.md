# Where the eleven-tick strip ends

A stationary clock can extend a storage or relay scheme only where its required rhythm survives. For the [free Quick Stop receiver](../free/README.md), Lean determines the exact last pair of adjacent sites that eventually repeats every eleven ticks.

The input has the usual fixed western field and sites 1 through 20 equal to `0xa5a8e`, with the low bit at site 1. Every site from 21 eastward is arbitrary, with no periodicity or finite support assumption.

| Site 3 behavior | Last eventually repeating pair | All pairs farther east |
| --- | --- | --- |
| Keeps the original rhythm forever | 19 and 20 | Never settle to period 11 |
| Reports a halt and loses the rhythm | 1 and 2 | Never settle to period 11 |

Every pair farther west than the listed pair also eventually repeats every eleven ticks. On a silent orbit this repetition starts at time zero. A single site can have a different status from a pair. In particular, site 21 alone loses eleven-tick repetition even on an indefinitely silent orbit.

## Why site 21 has to change

An unsuccessful trial leaves the clock armed. After the first three misses, 19 seven-bit operands at sites 21 through 27 are compatible with another miss. At every quiet trial the west input at site 20 follows the eleven low-first bits of `0x66f`.

* A low reading of site 21 at a trial forces a high at the next trial. The twelve cells 21 through 32 contain its entire eastern light cone over those eleven ticks. This checks seven low operands and 32 continuations each.
* Ninety-one consecutive high readings during missed trials are impossible. Requiring a high leaves twelve possible operands. The proof first tracks width seven, allowing a fresh and independent eastern bit on every tick. At each wider width, the newly tracked cell must itself obey Rule 30. A vertex without an incoming or outgoing edge cannot occur in the interior of a long path. The proof assigns ranks to such vertices and bounds how far they can occur from the two ends.
* At width 27, covering sites 21 through 47, the graph is empty. The accumulated margins are 493 ticks on each side. Ninety-one trial starts span 990 ticks, exceeding the 986 needed. These bounds need not be optimal.

Thus even a quiet orbit must change at site 21. If an issue intervenes, the existing site 20 lead theorem handles the first disruption and the permanent site 3 break forces more disruptions. For any start time and any nonnegative `n`, a pair at sites `20+n` and `21+n` disagrees with its copy eleven ticks later at some offset below `1018+n`. The single clock-side neighbor can be reconstructed from two successive readings of an adjacent pair by the Rule 30 equation. This propagates each discrepancy east with at most one tick of extra delay per site.

The result rules out extending a contiguous period-eleven clock through this interface. Longer periods, sparse sites, and relays that change state during quiet operation remain candidates. No queue exhaustion mechanism follows from the bound.

## Verification

* [Edge.boundary and Edge.compressed](../../../Rule30/QuickStopCadenceEdgeResult.lean) give the equivalence and a three-symbol observation bound. A high left cell lets the observer discard the right cell.
* [Edge.bound](../../../Rule30/QuickStopCadenceEdgeBound.lean) covers all times including the interval between a first issue and the site 3 report.
* [Edge.variation](../../../Rule30/QuickStopCadenceEdgeRise.lean) and [Edge.short](../../../Rule30/QuickStopCadenceEdgeRank.lean) cover silent intervals.
* [The graph generator](quick_stop_cadence_edge.py) writes four blocks with `--block 0` through `--block 3`. Lean checks the graph steps and ranks in the kernel.

```sh
python -m research quick_stop_cadence_edge
python -m unittest discover -s tests -p test_quick_stop_cadence_edge.py
lake build Rule30.QuickStopCadenceEdgeResult
```
