# A Toffoli table for any pair of lower taps

Choose a target among the [growing register bits](TWIN_GATED_PARITY_WAVE_WAKE.md).
Choose any two distinct lower bits. On the same Rule 30 orbit,
eight visits to this triple realize a Toffoli truth table with
**simultaneous physical outputs**. The remaining lower register
bits agree across the visits. Each input and output tap has a
fixed polarity for the eight visits.

[Toffoli theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceToffoli.lean) ·
[Physical copies](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceCopy.lean) ·
[Direct replay](bobbin_relay_rail_twin_gated_parity_wave_wake_write_face.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_write_face.py)

## What a visit does

Let a and b be the two decoded lower bits, z the decoded old target.
The output one tick later is (a, b, z XOR (a AND b)).
Setting z to zero gives AND. Setting it to one gives NAND.

Use d for the target lane and i and j for the two lower lane
addresses in the westward frame. At the input tick their physical
bits are a XOR p, b XOR q and z XOR c. The three polarities p, q,
c are constant across these visits.

| Lane at input | Lane one tick later | Physical displacement | Output bit |
| --- | --- | --- | --- |
| i | i+2 | One site east | a XOR NOT p |
| j | j+2 | One site east | b XOR NOT q |
| d | d | One site west | z XOR (a AND b) |
| d | d+2 | One site east | NOT (z XOR c) |

Every other lower register bit is copied with a complement too.
Copies are distinct from each other and from the updated target.
Once a tap has settled, the lane immediately west of it stays
low. Its eastern neighbor then evolves by OR with the tap, reaches
one and stays there. This forces the complemented copy two lanes
east on every later tick.

## Why the combinations occur

The [physical control](TWIN_GATED_PARITY_WAVE_WAKE_WRITE.md) at d−2
has an odd number of highs on the entire set of lower tap values
in a common four-tick phase. Partition that table into groups of
four by fixing all lower bits except the chosen pair. At least
one group has odd parity. The [four entries](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceOdd.lean)
are therefore AND up to fixed polarities. Each entry occurs with
both old target values a half-period apart. That supplies all
eight visits to the controlled XOR at the target.

The phase can be chosen in common for all pairs below a target.
The fixed other lower bits and the polarities can depend on the
pair. Other physical cells may differ. The theorem concerns a
truth table along an orbit. The physical control is the local bit
at d−2. The visits do not show that independently replacing the
two distant tap values would compute the same table, or that
another chosen gate will accept the three results.

## Checks

The [three-row comparison](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceEarly.lean)
certifies an early tap address without using a large worst-case
waiting time. The preceding lanes agree on rows a half-period apart.
The candidate must still differ after one more half-period.

The AVX-512 replay records all lanes from 0 through 214,258 on
49 successive rows. It finds taps 30, 118 and 214,124 in three
ordinary launches and checks the physical controls, writes and
copies. In the first launch, the eight visits begin at tick
534,759 and the observed polarities are (0,1,0). In increasing
decoded input order the outputs are

```
000  001  010  011  100  101  111  110
```

These dates and addresses are finite observations. The arbitrary
pair and rank result is proved separately in Lean.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceEarly
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_write_face
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_write_face --full
```
