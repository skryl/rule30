# A periodically moving shape gives the same signed decisions

The [signed reader](TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL.md) can
distinguish two payments with exactly the same pulse timings. Those
samples exclude a single solid moving boundary. They still admit a
very simple replacement for the whole space-time field.

Use **the same row at every tick**, with a possible shift one site west.
The entire pattern is a half-line, six low cells, one more high and then
zeros forever.

```text
                  endpoint       isolated high
                     ↓             ↓
west   … 1 1 1 1 1 1 1 0 0 0 0 0 0 1 0 0 0 …   east
```

The successive choices of wait or step west repeat periodically. The
program sets the period and the moves. The initial integer determines
only a translation in space and time. The shape has no other state.

**Every visit and alarm agrees with the signed Rule 30 computation.**
Even the [nonperiodic sequence of signs](TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL_GROWTH.md)
occurs at the same visits of this periodically moving shape. The
observation times can be highly irregular. The probes' contact rules
and unbounded separations still carry computational power.

## What the shape matches

The result covers a [whole interface](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteAdapter.lean)
of the [periodic divider](TWIN_GATED_BUNDLE_CHAIN_FLOW.md).
Start with any preset stream and initial rear for which the stream and
rear return together after some positive number of records. For every
natural initial front and every record, these samples agree.

* The entire unary front up to and including its first low.
* The updated unary count up to and including its first low.
* The sign of the old rear at the terminal pulse.

The physical rows elsewhere can differ, as can samples beyond the first
low. A new instruction that relies on another class of cells needs its
own analysis. This is a limitation of the specified observation rule.
It neither establishes nor excludes Rule 30 universality.

## How the separate high gives the sign

Use light-ray index `w=t+408−x`. The first low of the record's front
is at a moving boundary. Call this tick zero within the record.
For preset d and incoming rear b let e be 1 at b=0 and 0 otherwise.

| Event | Tick from first low | Ray from first low |
|---|---:|---:|
| Updated count ends | 780 + 15e | 1,120 |
| Read sign | 785 + 15e | 1,119 |
| Next front ends | 14,850 + 1,140d + 15e | 21,796 + 1,687d |

Let `U=780+15e` and `L=5(1−e)`. At relative tick t the ray of the
first zero after the half-line has advanced by exactly

```text
t + min(t,1120−U) + min(max(t−U−L,0),6606+547d).
```

It advances by one or two ray units, corresponding to a wait or
one westward step. At U the first zero is on ray 1,120. Every earlier
pulse sample on that ray was high. The sign sample is five ticks later
and six sites farther east. With a positive rear the boundary waits
for those five ticks, and the separate high occupies the sign site.
With a zero rear the entire shape moves west five times and the sign
site is blank.

[Phase](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouettePhase.lean) and
[Ray](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteRay.lean) join the segments at exact dates.
[Lap](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteLap.lean) and
[Shape](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteShape.lean) establish periodicity and unit speed.
[Tracks](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteTracks.lean) gives both trains and the sign.
[Shift](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteShift.lean) verifies the translated field
after a complete return and a delay.

## Repeated signed computation

[Bank](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteBank.lean) places the shape for any fitting table.
[Pulses](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouettePulses.lean) and
[Read](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteRead.lean) check each low, the sign and the
contacts. [Visits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteVisits.lean) and
[Outcome](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteOutcome.lean) cover all repeated contacts,
including the [fixed interpreter](TWIN_GATED_BUNDLE_CHAIN_CHARGED_COUNTER.md).
[Sequence](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteSequence.lean) proves the sign sequence
on the growing example cannot be eventually periodic even on this
replacement field.

## Independent checks

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteSequence
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_silhouette
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_silhouette
```

The [replay](bobbin_relay_rail_twin_gated_bundle_chain_silhouette.py) generates the
requests on the rigid shape and replays them on native Rule 30.
The AVX-512 runs agreed at all nine samples through tick 1,051,335 for
payment zero and all ten through tick 2,285,535 for payment one. The
sign at tick 232,775 and site −108,372 differed as expected. The
[tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_silhouette.py) check record joins, both speed
choices, the separated high, very large translations and successive
signed returns. These finite checks complement the all-input proof.
