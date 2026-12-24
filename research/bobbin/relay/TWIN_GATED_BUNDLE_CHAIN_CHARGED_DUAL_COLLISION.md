# Payment through a physical guard collision

A 195-ray guard now processes the signed payment before the observer
uses it. The same literal plate receives each passing pulse and each
terminal marker. The observer reads one guard cell and its immediate
Rule 30 successor, one tick later and one site east. It never samples
the [unary payment or its separate sign](TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL.md).

| Observed pair | Motion |
|---|---|
| 10 | Advance to the next pulse |
| 01 | Release at once |
| 11 | Wait another `15d` ticks on this ray, then release |

A low first bit identifies the zero payment. After a high first bit,
the next update distinguishes another pulse from a positive payment.
Neither sample alone separates all three actions.

## What collides

Let `n` denote the boundary of the common guard and use increasing
ray indices to its west. An ordinary pulse restores the entire
195-ray plate. At the terminal, a different short incoming word
reaches the same plate. The first nine input symbols determine all
three sites needed six ticks later.

| Input | Site n+12 | Site n+13 | Site n+14 | Next n+14 |
|---|---:|---:|---:|---:|
| Ordinary pulse | 0 | 1 | 1 | 0 |
| Zero payment | 0 | 1 | 0 | 1 |
| Positive payment | 0 | 0 | 1 | 1 |

The first three columns are simultaneous. The last entry is the
actual next Rule 30 value, `x14 XOR (x13 OR x12)`. The two active
outputs of the guard therefore supply an XOR directly in the cell
update. The observer uses only the last two columns.

[Collision cone](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollision.lean) ·
[Plate restoration](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionPlate.lean) ·
[Raw Rule 30 row](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionRaw.lean) ·
[Gate](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionGate.lean) ·
[Return](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionRoute.lean) ·
[Interpreter](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionLoop.lean)

The release has a fixed offset of ten ticks and fifteen rays relative
to the earlier signed scheme. A bounded change to the marker paths
absorbs it. The whole-row invariant and exact two-counter halt
equivalence survive under this new external protocol.

## Why a single decorated edge fails

Consider an arbitrary fixed Boolean profile with constant tails. It
may have either orientation, arbitrarily many bands or isolated dots
within a finite interval, and an arbitrary translation at each tick.
Only motion faster than one cell east per tick is excluded.

During one visit all waiting samples lie on a single eastward light
ray. Their coordinates in the moving profile are nondecreasing. To
match `10 10 10 …` the coordinate must increase strictly between
each two samples. Thus a profile constant on both tails outside
`[−N,N]` matches at most `N+1` complete waiting pairs per visit.

Lean exhibits two individual orbits with unbounded waiting counts.
The first uses the [nonperiodic growing example](TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL_GROWTH.md).
The second is the fixed 719-label interpreter running a one-instruction
counter loop. Even with motion specially chosen for either input,
no single finitely decorated translating profile can match all its
waiting samples.

[Bound](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionShape.lean) ·
[Growing orbit](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionLive.lean) ·
[Counter loop](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionSource.lean) ·
[Fixed interpreter](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionFixed.lean)

This rules out a specific substitute for the sampled field. Infinite
striping, multiple profiles and time-varying decorations are outside
the bound. The marker contacts are external, their separations can
grow without bound, and the theorem does not supply a local autonomous
Rule 30 halt signal.

## Independent replay

For dimension 2, width 4 and input 0, the two payment choices use
`10` at ticks 232,755 and 232,756. At ticks 232,785 and 232,786,
sites −108,378 and −108,377 give `01` and `11`, respectively, on
the two runs. A native AVX-512 replay follows each original row to
the next alarm. The returns are at ticks 987,360 and 1,974,585.
Only the second run signals a stop.

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_collision.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_collision
```

The tests include a separate bitwise propagation of the guard and
arithmetic window checks. Only the small paired rows are run through
the native orbit engine. The unbounded results are Lean proofs.
