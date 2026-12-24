# A physical write depends on every lower register bit

The [growing register](TWIN_GATED_PARITY_WAVE_WAKE.md) has an
additional property. On a single ordinary orbit, for each target
tap n there is a common sampling phase where an adjacent Rule 30
control **depends on every one of the n lower bits**. For each
lower bit, two visits agree on the other lower bits and the old
target but differ on that bit, the physical control and the new
target. Both old target values occur. The visits are observations
of the orbit and require no intervention.

[Main theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteResult.lean) ·
[Physical gates](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteGate.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_write.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_write.py)

## One gate on every subsequent tick

Keep the west-moving coordinates of Wake. Let L[d,t] be the
ordinary cell at site O−t+d. Once the tap at lane d settles, its
immediate western neighbor at d−1 stays zero. The following
controlled XOR is an actual Rule 30 update.

```
L[d,t+1] = L[d−2,t] XOR L[d,t]
              control      old target
```

For adjacent register ranks let p be the earlier tap's half-period.
There are [four visits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteLinks.lean)
at spacing p giving the following values. The first can be found
within 2p ticks of any sufficiently late starting date.

| Visit | Earlier tap | Control | Old target |
| --- | --- | --- | --- |
| t    | u  | a  | b  |
| t+p  | ¬u | ¬a | b  |
| t+2p | u  | a  | ¬b |
| t+3p | ¬u | ¬a | ¬b |

All lanes from 0 to just before the earlier tap agree on those
visits.

## Why every lower bit matters

The target at rank n complements after P = 4·2ⁿ ticks. Therefore
the number of high controls over those P updates is odd. At least
one of the four phases sampled every four ticks has an
[odd count of highs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWritePulse.lean).
At that phase the 2ⁿ lower words occur exactly once each. The
control and the lower words repeat after P ticks, while the old
target complements.

Fix any coordinate of the lower word. Pair the words which differ
only at that coordinate. If all paired controls were equal then
the total number of high controls would be even. A differing pair
must exist. [Selecting either half of the cycle](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteControl.lean)
supplies the same old target value at both visits, so the two
updates have different results.

This is a Boolean function of the simultaneous lower tap values
along the settled cycle. Other cells between taps may differ on
the same visits. The argument gives neither arbitrary programming
of that function nor a way to change just one tap on demand.

## Reproduction

The [row comparison](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteReplay.lean)
lets the native runner record whole strips at one common date
instead of assuming tap addresses. The default example inspects
the first two taps at lanes 30 and 118. The full replay checks
ten launches, including gates after a computed result.

The longer replay finds the third tap at lane 214,124. At tick
3,438,567 the selected four-tick phase gives the raw control
table `0100` for words 0, 1, 2, 3 with the first tap as low bit.
The physical control is **first bit AND NOT second bit** on these
visits. With old target zero the next target equals that function,
and with old target one the next target is its complement. This
particular table and address are finite AVX-512 observations.
The arbitrary-rank dependence theorem does not assume them.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteReplay
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_write
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_write --full
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_write --deep
```
