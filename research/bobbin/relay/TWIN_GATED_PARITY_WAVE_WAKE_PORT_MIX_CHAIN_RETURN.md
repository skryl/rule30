# A computed accumulator returns to the growing register

The [mixed program](TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN.md)
ends with three fixed reset cells immediately west of the computed
bit. They match the three cells before an actual tap of the loaded
register at an appropriate phase. This gives a way to **attach
the computed bit to the growing register and read it forever**.

[Program and return](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnFamily.lean) ·
[Infinite invariant](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnStore.lean) ·
[Direct readout](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnRead.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return.py)

## One launch and no intervention

Choose any positive loaded width and any one lower bit. As before,
the independent arithmetic bit and the lower bit produce AND five
ticks after the mixing point. The user can supply any finite list
of three-tick commands that keep, complement, clear or set the
accumulator. Up to three identity instructions align the return.
None of this alignment depends on the inputs.

For a reference tap D, the preceding cell is always low once the
tap is active. The two cells before that must agree. This follows
from the next low in the Rule 30 update. At least once in every
half-period the control D−2 must be high, since it flips the tap.
The preceding three cells are then exactly `110`, matching the
[reset](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnKey.lean).

Let T be the return tick and O the original moving-frame origin.
The initial row from site H = O + D − 2T eastwards stays unchanged.
At return, lanes D through D+3 still contain the three reset cells
and the accumulator. Everything strictly west of D is prescribed
by the chosen reference. The [inverse](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnPatch.lean)
determines this part at tick zero by Rule 30's left permutivity.
For equal lower words the entire new western patch is identical
for the two arithmetic choices. The right side is eventually
blank. At sites −908−q with q at least 48T the left tail is the
same period-28 band with absolute index q+23 in every launch.
The change of three in the phase comes from the new origin O+3.

The proof keeps the loading samples, both mixed operands, every
command pair and all accumulator samples. No row replacement
takes place during the simulation.

## Unbounded readout

Let P be the tap half-period and b the computed bit. In the
**original** frame, at S = T + 2Pk for each positive k, the
following are literal Rule 30 samples.

| Tick | Lane | Value |
|---|---|---|
| S | D+3 | b |
| S+3 | D+6 | NOT b |
| S+P | D+3 | NOT b |
| S+P+3 | D+6 | b |

The second lane is a resident [feedback NOR](TWIN_GATED_PARITY_WAVE_WAKE_NOR.md).
A high reference control places two opposite input values on
successive ticks. Two NOR writes then remove any dependence on
the former resident bit and emit the second value. This happens
repeatedly on the same autonomous orbit. All lower taps follow
one reference and the unbounded family of higher stations is
present on this orbit as well.

The return preserves the computed bit modulo a known clock.
The following stations have unbounded periods. There is no proof
of independently reading and rewriting those stations, dynamic
choice of further commands, or a general halt detector.

## Checks

The compact replay checked the full earlier program and 64
periods. The deep AVX-512 run used tap addresses 30, 118 and
214124 with two lower words and both debit choices. It loaded at
tick 18447, mixed at 143975 and reached the permanent register at
143992. It checked 256 following periods. Both the restored tap
and the later NOR gave the four literal outputs `0001`.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnRead
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return --deep --rounds 256
```
