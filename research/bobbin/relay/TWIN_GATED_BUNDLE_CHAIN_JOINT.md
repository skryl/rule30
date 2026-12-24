# A single addressed pulse on one fixed trajectory

For every natural number `j`, the same sequence of Rule 30 sites
contains exactly one high. With the front initially zero, sample
the following cell for each `r ≥ 0`.

```
tick     293 + 14850 r
site     292 − 6946 r
value    1 exactly when r = j
```

The theorem covers every earlier and later sample. It requires
neither a first-hit convention nor an upper deadline. The observer
may skip any number of stages and test a single address directly.
The same site one tick earlier is high exactly for `r < j`.

## Where the signal comes from

The front pulses reach the 713-ray PLUS record with a terminal
marker determined by the rear. Only the first two rays of that
record are needed. Earlier pulses restore both bits.

| Entering word | Tick 7 on ray 0 | Tick 8 on ray 1 |
|---|---:|---:|
| Ordinary pulse | 0 | 0 |
| Marker with an occupied rear | 1 | 0 |
| Marker with an empty rear | 0 | 1 |

Those consecutive samples occupy **one physical site**. From a
stage with front `i`, the front stays there as the rear drains.
At the crossing both the terminal marker and the empty rear are
present. The following front has increased, so the old sample
phase cannot fire again. This remains true even for western programs
that load new rear values after the first crossing.

[Local gate](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJoint.lean) ·
[Forward samples](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJointRaw.lean) ·
[No second hit](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJointClear.lean)

## Encoding and verification

For arbitrary front `i`, add `15i` to both the time and site.
Two encoders satisfy the same theorem. The compact version uses
`j` positive records on the west, then one fixed 21,796-cell
period continuing forever. The finite east prefix has
`11779 + 2932 floor((i+j+11)/22)` sites. Its exterior is zero.
This signal is an exact test of a clearing register. There is
no claim that the register counts down a universal computation.

[Existing encoder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJointOrbit.lean) ·
[Compact encoder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJointPatch.lean)

The independent replay checks the two-ray transition and six complete
Rule 30 evolutions through four stages past the unique high. The
largest of these uses front 2 and rear 24.

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_joint.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_joint
```
