# Every counter program is available at other starts on the same line

The [serial reader](TWIN_GATED_BUNDLE_CHAIN_SPINE.md) has an exact
answer when it starts at the prescribed origin and follows each
return. Merely looking for the same stop command along its track
**gives false positives on a nonhalting input**. In fact, any
installed row offers alternative starting points for every two-counter
program and input, arbitrarily late. This includes the complete
subsequent run of the reader, with all its physical measurements.

The alternative starts are at different places and times. No edits
or restarts of Rule 30 are involved. Selecting the starting point
and following the prescribed route both carry information.

## Why every candidate is live

Let i be the argument initially loaded at the front, with scale d.
Use E = 5G−1 and the original notation in (tick, ray) coordinates.

```text
B(r,z) = (123360 G r + 15 z, 181116 G r)
P(k)   = B(d k, (E−1)d k)
```

At P(k) the periodic table has completed k whole periods. It
credited E d k pulses and spent (E−1)d k. The new front is
therefore d(i+k). The rear is empty and the original table is ready.
This works for **every** k, including the ones the interpreter skips.
[Atlas.all](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlas.lean)
proves the whole live configuration invariant.

The external reader started at P(k) simulates argument j = i+k.
If j is active, its next position is exactly P(next(j)−i).
Otherwise it reports stop. Thus the set of live starts and all
transitions from them form an infinite directed graph on a single
Rule 30 orbit. Only the path from P(0) answers the original question.
[Transitions and readout](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasGraph.lean)

## The literal stop cells form a periodic sequence

From P(k) the first low is after i+k forward strides. Its absolute
coordinates simplify to

```text
r = (d+1)k + i
C(k) = B(r, E r + d i)
```

Hence the candidate commands sit on one straight track. The stop cell
is a fixed offset from C(k), at tick offset 15990 G + 15675 and ray
offset 23483 G + 22931. It is low exactly when the table has a stop
at (i+k) modulo d. Every stop entry recurs with period d on this
track, whether or not the requested execution reaches it.
[Coordinates, samples and period](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasLane.lean)

For the 719-label interpreter, take Dudenhefner's
[Example 3](../../../Rule30/TwoCM.lean) at label zero with both
counters zero. It runs forever. The very same program with the first
counter equal to one halts, so the fixed interpreter has a reachable
stop entry. [Atlas.falseHits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasFalse.lean)
proves that even the first input has arbitrarily late low stop cells
together with successful first-low scans at valid but unvisited starts.

## Any computation can start arbitrarily late

Choose a requested initial state and a lower bound N on the date.
In the growing encoding replace its inert factor 13 by 13 + 6(i+N).
It is still at least 13 and congruent to 1 modulo 6, so the same
counter tests and program apply. The new argument j is at least
i+N. Its starting point P(j−i) is on the same line, no earlier
than tick N.

[Atlas.restart](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasLoad.lean)
covers arbitrary finite instruction tables.
[Atlas.universal and Atlas.pair](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasFixed.lean)
specialize the result to the fixed interpreter. For every row it
installs, both halting and nonhalting readings exist past every
horizon. The choice of a later start is an external encoding. A
successful autonomous construction still has to recognize the
particular path originating at time zero.

## Finite check

Use G = 6, d = 2, initial argument 0 and the table that sends
2q to 4q+2 and stops on odd arguments. The selected arguments are
0, 2, 6, 14, 30 and so on. They are all even. Candidate 1 is skipped.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasFalse
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_spine_atlas
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine_atlas
```

The [AVX-512 replay](bobbin_relay_rail_twin_gated_bundle_chain_spine_atlas.py) sampled one
orbit at both sets of addresses. For candidate 0 the stop cell is
high at tick 111,615 and site −51,806. Its next origin is P(2) at
tick 2,962,320. At candidate 1 the stop cell is low at tick 2,333,400
and site −1,090,109. The latter report is already present before the
first selected return. Only the two first scans and their fields are
replayed. The all-times claim for the fixed interpreter is the separate
Lean result above.
