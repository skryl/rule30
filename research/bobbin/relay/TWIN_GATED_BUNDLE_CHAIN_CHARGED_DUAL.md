# A signed physical payment

The [charged return](TWIN_GATED_BUNDLE_CHAIN_CHARGED_ROUTE.md) can now
choose its next movement from a rear sign. The sign carries information
missing from the magnitude samples. Both signals are raw Rule 30 cells.
This is still a moving external observer.

## A pair with identical timings

Take dimension 2, width 4, initial integer 0, zero multiplier and a stop
in residue 1. Change only the constant paid by residue 0. The two runs
have identical decision samples until the sign.

| Physical event | Pay 0 | Pay 1 |
|---|---:|---:|
| Index | 0 | 0 |
| Opcode | 2 | 2 |
| Credit at tick 232,740 and site −108,408 | 1 | 1 |
| Credit at tick 232,770 and site −108,378 | 0 | 0 |
| Sign at tick 232,775 and site −108,372 | 0 | 1 |
| Release tick | 232,776 | 232,806 |
| Return tick | 987,360 | 1,974,585 |
| Stop on next visit | no | yes |
| Eventual stop | never | yes |

The control waits two pulses when the sign is high. This changes the next
marker contact. The first low of the credit channel alone cannot distinguish
the outcomes.

## Observer geometry

At the usual charge scan origin, move into the trailing half of the
payment slot by `z=2d−r−1` records. This requires `G≥2d`, which the
[fixed interpreter](TWIN_GATED_BUNDLE_CHAIN_CHARGED_COUNTER.md) satisfies.
In time and leftward light-ray coordinates the two displacements are

```
credit  (780+14850z, 1120+21796z)
sign    (785+14850z, 1119+21796z)
```

Advance both at stride `(15d,0)`. For `i=dq+r` and a selected affine line
`(a,b)`, the credit's first low occurs at `aq+max(b,1)`. Its terminal
companion reports `b≠0`. The two tracks need to run in parallel, since
the sign lies six sites east only five ticks after the credit. Their
signals can meet one tick later at the sign's site. The signal waits
another `15d` ticks on the same ray if the sign was high. The resulting
release is at the true successor displacement plus a fixed shift. A
bounded adjustment removes that shift before the final contact.

## A control against a single moving boundary

In the positive case the terminal low and the high sign exclude a single
boundary with highs to the west whose eastward speed is at most one cell
per tick. Even an arbitrary choice of its starting point, trajectory,
program and input cannot let the high region overtake that six-cell gap.
The reverse polarity fails on the first high followed by a low along an
eastward light ray. This excludes one precise substitute for these raw
samples. It does not exclude two boundaries, a decorated threshold, a
different observation scheme, or an observer capable of computation by
itself.

[`DualTwins`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualTwins.lean)
checks the paired timing and both wall obstructions.
[`DualLoop`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualLoop.lean)
proves retesting indefinitely, opposite terminations and the full
two-counter equivalence under the signed protocol. The probes can become
arbitrarily far apart. No autonomous local detector has been derived.

The optional tests check synthetic pulse trains. Native AVX-512 runs
check the actual paired cells and continue through the second alarm on
each original unedited orbit.

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_charged_dual.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_dual_route
```
