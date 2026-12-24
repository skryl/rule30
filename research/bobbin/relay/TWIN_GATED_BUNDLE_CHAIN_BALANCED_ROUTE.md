# Returning the unscaled result with no phase counter

The [balanced physical payment](TWIN_GATED_BUNDLE_CHAIN_BALANCED.md)
now supports arbitrarily many instructions on one Rule 30 orbit.
The first low selects the opcode, the two-cell collision determines
release and four meetings between external markers identify the next
origin. No branch or offset depends on a running residue counter.

## Return coordinates

Use `B(k,z) = (123360Gk+15z, 181116Gk)` for elapsed ticks and
ray displacement. Let `E=5G−1`. Write `i` for the input of this
visit and `n` for its successor. These variables label the proof.
The actual observer never loads either value into a marker.

1. The opcode chase meets its reference at the payment contact.
2. A separate marker from the first low meets a beacon at
   `B(3di+d, (3Ed+1)i+Ed)`.
3. A marker launched from the payment contact with a fixed offset
   meets one launched at the collision release. Their respective
   strides are `B(d,Ed−1)` and `B(d,Ed−1−d)`. They each take
   exactly `n` strides.
4. After a bounded shift, the third meeting sends a marker with
   stride `B(2d−1,E(2d−1)+a)` toward the beacon's continuation,
   whose stride is `B(d,Ed−1)`. The unique meeting is the next
   origin.

At the fourth meeting the arrival is `B(R,Z)`, where
`R=d(3i+1+n)` and `Z+n=i+ER`. The frame index is an exact
multiple of the program period. The rear is empty. Delaying by
`15Z` ticks consumes precisely enough pulses to expose the new
front `n`. The whole later row admits another invocation with
the same western program.

[Beacon](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedBeacon.lean) ·
[Carrier](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedCarrier.lean) ·
[Fourth meeting](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedLand.lean) ·
[Route](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedRoute.lean) ·
[Return invariant](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedPort.lean) ·
[All visits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedLoop.lean)

## Fixed interpreter

The 719-label interpreter uses `d=4314` and `G=55,844,732`.
One western period has 43,633,411,510,654,368 cells. The initial
patch contains the unscaled integer and the eastern background is
zero. Lean proves that the external alarm at a valid visit agrees
with the simulated stop condition. Some visit reports a stop if
and only if the original two-counter machine terminates.

[Patch](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFilm.lean) ·
[Compiler bound](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedCounter.lean) ·
[Fixed interpreter](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFixed.lean)

The acting markers still live outside the automaton and preserve
information in unbounded separations. Recovering the simulated
path by these meetings does not establish a local, autonomous
Rule 30 halt event.

## Checks

Two small AVX-512 replays use `d=2`, `G=3`, input 0 and the
two constant payments 0 and 1. The return ticks are 740,580 and
1,481,145. Only the second successor triggers the next stop.
All samples in each replay come from its original evolving row.
The 360 single-return and 100 linked arithmetic cases exercise
the scheduler separately from the native runs.

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_balanced_route.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced_route
```
