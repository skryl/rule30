# Recurring physical NOR beside every generated tap

Every [generated register bit](TWIN_GATED_PARITY_WAVE_WAKE.md)
feeds a NOR circuit within eight cells. The two logical inputs
are adjacent real cells, with at most one fixed inversion. Every
one of the four combinations recurs within a bounded interval.
All gates run on one orbit, and taking every third tap guarantees
disjoint regions. No truth-table lookup or intervention is needed
for the Boolean operation itself.

[Main theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorNetwork.lean) ·
[Physical inputs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorTruth.lean) ·
[Mode test](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorMode.lean) ·
[Feedback](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorClock.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_nor.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_nor.py)

## A local gate with two possible placements

Let d be a settled tap with half-period P = 4 · 2ⁱ. Number
neighboring lanes by their offset from d, with all lanes moving
west at speed one. At sufficiently late times lane 1 is high.
Lane 2 is the complemented previous tap. Call the values on lanes
2 through 8 respectively A, B, C, D, E, F and G. Primes denote
the following tick. Rule 30 gives

```
B′ = NOT (A OR B)
```

If A and B ever both become high after synchronization, this
direct NOR sees all four pairs in every 2P ticks. Its output B′
is itself the next resident input. The half-period flip of A
guarantees consecutive equal bits and consecutive unequal bits.
The four consecutive pairs of A supply the remaining three
cases of the NOR table.

Otherwise A is forced into consecutive equal pairs. A pair
boundary can be chosen with B low in both halves of the period.
At the next tick B is the complement of A. Absence of a double
high in either half forces A to stay the same, then B resets.
Lane C soon becomes high at every pair boundary. At this rate,
E and F are consecutive symbols from A, and D equals E. Thus

```
F′  = E XOR (E OR F) = NOT (E OR NOT F)
F″  = E
G″  = NOT (F OR G)
```

The gate at offset 7 sees all four pairs E, F because the
pair-rate symbol stream is inverted after P/2 symbols, still
an even delay. It uses the fixed polarity NOT F. The next pair
uses the previous E as its resident value. A second NOR at
offset 8 feeds its own output back after two ticks. The theorem
does not require all four pairs to occur at that second NOR.

A finite test of A and B for 2P ticks determines the placement.
If the tap's guaranteed settling tick is R, the test starts at
R + 2P + 3. Starting anywhere from then on, either placement
realizes all four logical pairs within 3P + 7 ticks. The test
only identifies what the underlying dynamics are doing.

## Checks and limits

In an AVX-512 replay beginning at tick 534756, the tap at 30
uses the paired placement. Taps 118 and 214124 use direct NOR.
The replay checks each actual transition, recurring truth tables,
and the two-tick feedback in the paired case. A separate unit
test drives the conditional local model with all 272 possible
half-period words of lengths four and eight. Those synthetic
inputs test the local lemma only.

These circuits are driven by the generated register. Their
inputs occur autonomously, with no claim of independent program
control. The result supplies neither general wiring between NOR
units nor a halting criterion.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorNetwork
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_nor
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_nor --deep
```
