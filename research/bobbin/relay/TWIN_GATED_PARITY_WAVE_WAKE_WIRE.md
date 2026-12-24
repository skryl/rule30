# Eastward transfers between generated register bits

On the [westward register](TWIN_GATED_PARITY_WAVE_WAKE.md), one
fixed physical source supplies transfers to arbitrarily distant
targets. An unbounded set of sources each has this property.
There are two distinct claims.

* On a **single orbit**, two visits send opposite bits east. The net
  XOR correction is identical on the two flights. A later gate has
  the same old target, receives opposite controls and changes its
  answer. When the controls arrive, all lower register taps except
  the selected source agree across visits.
* For each flight, a **second initial row** differing at one site
  reverses the source and the target write. This tests causality
  directly. No cells are changed during execution.

[Paired visits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWirePair.lean) ·
[One fixed source](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireReach.lean) ·
[Single input cell](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireTransfer.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_wire.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_wire.py)

## Following one bit

Use the same westward coordinates, site O−t+d at time t for lane d.
At a settled target d the lane d−1 is permanently low. Its input
cell at d−2 controls a [physical XOR](TWIN_GATED_PARITY_WAVE_WAKE_WRITE.md).
For a lower tap at lane i of the same spatial parity, take
k = (d−i−2)/2. Move one physical site east every tick, increasing
the lane by two. Starting at i reaches d−2 exactly k ticks later.

Each step sends the old bit XOR the OR of the next two eastern
cells. Call the XOR of all those ORs the correction. It depends
only on the strict eastern continuation of the departure site.
The next result at d is therefore

```
old target XOR departing value XOR correction.
```

## The two comparisons

The [dependence result](TWIN_GATED_PARITY_WAVE_WAKE_WRITE.md) finds
two arrivals with the same old target and contrasting controls, whose
lower words differ only on coordinate i. Shifting both observations
back k ticks preserves their first unequal register bit after settling.
Equalities on a prefix of m register bits are exactly congruences
modulo 2ᵐ in the four-tick sample index. Consequently the departures
differ too. The two corrections must agree. Intermediate cells need
not agree separately.

This works for every lower source of the same spatial parity as
the target. At least one parity class has unboundedly many tap
addresses. The theorem uses later departures for farther targets.
It does not send one identified launch bit through infinitely many
gates.

For a departure at tick s and lane i, toggle only initial site
O−2s+i. Rule 30 is permutative in its left argument, so this change
reaches the source and leaves all more easterly cells untouched
at that tick. It therefore leaves the whole correction, the target
guard and its old value unchanged. The control and next target flip.
A sufficiently late contrast lies west of the original arithmetic
input, preserving [both count diagnostics](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireLaunch.lean).
The second row need not retain the complete register or schedule
of the original.

## Checks

The direct AVX-512 replay follows all 43 steps between lanes 30
and 118. The deeper replay follows 107,046 steps from lane 30 or
107,002 steps from lane 118 to the control of lane 214,124. For
both old target values the measured correction is one on the
first route and zero on the second. Each visit is also tested by
changing exactly one site in a new initial patch. The two routes
can share a final segment and even the same tick-zero contrast.
They do not give independent simultaneous input wires.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireLaunch
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_wire
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_wire --deep
```
