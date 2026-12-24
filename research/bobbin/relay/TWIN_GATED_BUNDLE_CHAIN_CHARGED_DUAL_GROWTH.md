# A nonperiodic sequence of signed decisions

The [signed payment observer](TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL.md)
can use the same multiplier on every visit and receive a sequence of
physical signs that is never eventually periodic. The signs control a
30-tick delay that changes its next return.

Fix width five and dimension two. Give both lines multiplier three.
If the current integer is `i=2q+r`, pay `1−r`. The update is

```
i' = 3q + 1 − r
```

The opcode is always five. The observed credit train ends at `3q+1`
for either residue. Only the rear sign distinguishes the two payments
in this train. Swapping the two payments keeps every first-visit
sample coordinate and credit value identical for any initial integer.
The terminal sign and the next integer both change.

For `i≥4` every step strictly increases the value. If two values have
the same sign, their parities agree. Their difference therefore changes
by a factor of three halves. Matching the first `n` signs requires the
original difference to be divisible by `2^n`. Any two distinct values
must eventually give different signs. A periodic tail would give two
different values sharing all later signs.

The theorem concerns the sequence in order of **visits**, whose times
are selected by external moving probes. No fixed-site periodicity result
follows. The sign is a physical sample and is also predictable from the
parity for this particular program. The result does not exclude more
general substitutes for the observer's sampled signals.

[Table and paired samples](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualGrowth.lean) ·
[Arithmetic separation](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualVariation.lean) ·
[Physical observations](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualRead.lean)

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_growth.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_growth
```

The separate AVX-512 check compares both physical stocks at input zero
to limit the cone. The low arrives at tick 279,615 on both. The two
release ticks are 279,621 and 279,651. The unbounded result is a Lean
proof, independent of the numerical replay.
