# Loading an arbitrary register word beside a live arithmetic result

Choose n and supply an arbitrary n-bit word. At one common tick
the first n [generated taps](TWIN_GATED_PARITY_WAVE_WAKE.md) hold
that word. Tap n holds the result of a live comparison on the
[two-count machine](TWIN_GATED_BUNDLE_REREAD.md). The next ordinary
Rule 30 tick updates the comparison bit by XOR with a control in
the loaded region. Every later tick preserves the distinction
between all 2ⁿ⁺¹ combinations. More taps and their
[local NOR circuits](TWIN_GATED_PARITY_WAVE_WAKE_NOR.md) keep
appearing beyond this finite initialized region.

[System theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortSystem.lean) ·
[No merging](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortKeep.lean) ·
[Nonlinear faces](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortToffoli.lean) ·
[Separate inputs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortSides.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_port.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_port.py)

## Joining the two inputs

Use a fixed reference orbit such as the zero-count template in
the system theorem. For a sufficiently late reference phase the
n lower taps enumerate all words, with one possible start in the
first 2ⁿ frames of that phase. The [encoder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortIndex.lean)
finds it by choosing successively whether to advance 2ⁱ frames
to invert tap i. For each word the receiver copies the reference
prefix through the lane **immediately before** tap n. It contains
the guard and control, but excludes the resident tap-n cell.

The arithmetic launch has counts i and j, with i ≥ [j ≠ 0].
Its live pulse is [i − [j ≠ 0] ≠ 0]. For instance, fixing i = 1
and taking j = 0 or 1 supplies either value. The western receiver
is identical for both choices. It is compiled backwards through
the known arithmetic pulse prefix. The alignment translates the
row and includes up to three fixed initial ticks, independent of
the word and counts. At most six sites of the final initial patch
can depend on both input groups. The absolute periodic west and
blank east are fixed. The original [front and rear reads](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortReadout.lean)
still work at translated coordinates.

## Why the loaded word survives

Both values of the incoming pulse complete a genuine physical
prefix. The reference half-period of tap n leaves every earlier
lane unchanged and inverts that tap. Thus exactly one of the two
phases agrees with the entire initialized half-line. The westward
frame has a one-sided update, so agreement persists at every later
tick. The [tap identification proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortAddress.lean)
shows that the locations are the new orbit's own selected taps.
At any common elapsed time the physical tap vectors of two
launches agree exactly when the loaded words and the original
pulse bits agree. Individual bits can change during this process.

For any two chosen lower coordinates the compiler admits a fixed
choice of remaining word bits and input polarities giving a
Toffoli truth table, with the arithmetic bit as target. All eight
cases use different initial inputs at the same sites and date.
The encoder prepares a full reference prefix, **including the
first nonlinear control**. Its computation may be very expensive.
The first update proves physical coupling and permanent retention.
It does not establish a general circuit compiler, autonomous
reloading or an intrinsic halt test.

## Checks

The compact AVX-512 replay uses front 1 with rear 0 or 87 and a
shared receiver for each word. The deep run initialized taps 30,
118 and 214124 at tick 18447. Its first control table was `0100`
in increasing lower-word order, with tap 30 least significant.
For all eight cases it compared every lane from zero through tap
214124 against the selected reference phase for 33 consecutive
rows. It checked the separate initial regions, the front read and
the eight distinct tap vectors at every one of those dates.
The replay uses earlier reference settling confirmed by actual
prefix comparisons. The Lean bounds are more conservative.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortReadout
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_port
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port --deep
```
