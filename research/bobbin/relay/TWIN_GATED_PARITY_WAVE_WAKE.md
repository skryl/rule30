# One changed zero supplies an unbounded sequence of register bits

The [westward gate chain](TWIN_GATED_PARITY_WAVE.md) has a second
use. Its result can initiate a family of physical bits with exact
periods 8, 16, 32 and so on. On **one fixed launch**, for every n,
the first n bits eventually visit all possible n-bit words exactly
once per cycle when sampled every four ticks.

[Activation](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeDrive.lean) ·
[Increasing addresses](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeRising.lean) ·
[Exact periods and register](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeRegister.lean) ·
[Forward replay](bobbin_relay_rail_twin_gated_parity_wave_wake.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake.py)

## Where the register comes from

Use the fixed period-28 west and blank east of Wave. Let t₀ be the
tick when the arithmetic signal first enters the program, and T the
tick after its last instruction. With an empty program T = t₀.
Set O = 2t₀ − 908. Lane d at tick t means the ordinary Rule 30
site O − t + d. This frame moves one site west per tick.

All lanes d ≤ 0 now match the periodic background. The output is at
lane 1. The condition for this construction is that the output at T
disagree with the background bit there. For an empty program this is
**exactly** a successful debit leaving a zero front. For example,
front one and any positive rear suffice. For other lists the
condition uses the actual last result of the gates. Agreement on
lane 1 alone makes no prediction about more distant disturbances.

A period-four wave repeats on the west, and a difference at lane 1
persists at every later tick. From left to right the local law is

```
L[d,t+1] = L[d−2,t] XOR (L[d−1,t] OR L[d,t]).
```

When two preceding lanes repeat with period p, within p more ticks
the new lane either repeats with period p or complements after p
ticks. In the latter case its immediate western neighbor remains
zero forever. This follows by comparing two visits p ticks apart.
Once they agree, they stay equal. Any high on the intervening lane
forces such agreement.

## Why the periods must grow

Suppose the first 28·4ᵖ+1 lanes were all settled with period p.
Record p ticks on each consecutive pair starting at 0, 28, 56, …
through 28·4ᵖ. There are more pairs than possible records. Two
pairs agree forever.

Rule 30 determines the western neighbor from two consecutive lanes
and the next tick of the eastern one. Hence the agreement propagates
west to a comparison between lane 1 and a known background lane at
the same spatial phase. This contradicts the recurring difference.
The [bound](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeLimit.lean)
is conservative.

For each p = 4·2ᵐ inspect lane d starting at one, at ticks T+dp and
T+(d+1)p. [Stop at the first difference](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeScan.lean).
The preceding argument proves that this finite scan succeeds. It is
a diagnostic, and has no role in the dynamics. The chosen lane
complements after p ticks forever starting at T+dp, with exact period
2p. All earlier lanes repeat after p ticks. Doubling p therefore
selects a strictly farther lane.

For any finite width wait until its selected lanes have settled.
The highest bit complements half a cycle apart while all lower
bits repeat. [Induction](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWords.lean)
gives the full set of words and excludes collisions. Their order
need not be ordinary binary order.

## Replay and remaining work

The first two measured lanes are 30 and 118 in all ten compact
launches. For front and rear both zero the two-bit trace after
settling begins 0, 1, 2, 3 for one guard and 2, 3, 0, 1 for the
other. Each replay first finds the addresses from raw comparisons
and then checks fresh samples of the cycle and the low neighbors.
These numerical addresses and phases describe the replay. The
infinite proof does not assume them.

This is unbounded recurrent state with a known register cycle.
Each finite observation width has its own settling time and
addresses. These results do not program arbitrary changes to the
register, route them into new count operations or detect a general
halt.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeRegister
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake --full
```
