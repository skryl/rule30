# Reusing a physically selected successor

The [charged row](TWIN_GATED_BUNDLE_CHAIN_CHARGED.md) now supplies every
successive step to one observer. All tables with dimension `d` and slot
width `G` share the exact same observer. The periodic punches supply the
instructions. Every return is a later view of the original unedited
Rule 30 row.

## Following a physical change

Here is the smallest paired replay used for the return theorem. Both
runs start with integer zero, dimension two and width four. Residue one
is a stop. The residue-zero line ignores the quotient and pays either
zero or one. Only one slot of the periodic stock has changed.

| Event | Pay 0 | Pay 1 |
|---|---:|---:|
| Bounded opcode | 2 | 2 |
| Cell at tick 187,410 and site −87,230 | 0 | 1 |
| Successor low, tick | 187,410 | 187,440 |
| New origin, tick | 987,360 | 1,974,585 |
| Next integer | 0 | 1 |
| Halt signal at next visit | no | yes |
| Eventual halt | never | yes |

A native AVX-512 replay checked the raw cells through the second alarm.
Lean proves the infinite conclusions. An observer independent of the
initial periodic stock could not decide these cases from their identical
finite data patch alone.

## Four contacts

Use the slot and pulse coordinates `B` of the charged scan. Write
`S=2G+1`, `P=2d+2`, and let `r` be the finite phase at the index low.
All strides below are fixed or selected from finite banks. The letters
`i` and `n` count arrivals in the proof only.

1. The charged scan uses one contact to begin reading the successor.
2. In parallel, launch a beacon at `B(h,Gh)` for each phase, where
   `h=4d−2r`. Its stride is `B(P,GP+S)`. From the index low, hop by
   `B(h,Gh)` then follow with `B(2d,2dG)`. They meet after `i` strides.
3. At the start of the successor scan send a marker of stride
   `B(4d,C)` where `C=4dG−S`. The actual low starts a chaser of
   stride `B(4d,C−d)`. Their contact occurs after `n` strides of each,
   where `n` is precisely the new integer.
4. From the second contact follow `B(4d,C)`. From the third, complete
   the slot, add `B(h−2,0)`, then advance in 15-tick strides on one ray.
   Their meeting starts the next scan.

The last event is at `B(R,Z)` with

```
R = h + Pi + 4dn = 2d(2+i+2n+floor(i/d))
Z = Gh + (GP+S)i + Cn
Si + GR − Z = Sn.
```

The first identity restores the periodic program. The last leaves the
scaled result as the new front with a cleared rear. The proof establishes
the entire later-row invariant, including arbitrary future iterations.
The formula is absent from the probe protocol.

## Scope and checks

[`ChargedRoute`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedRoute.lean)
defines the contact protocol without a program parameter.
[`ChargedLoop`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedLoop.lean)
proves existence, uniqueness, the whole-row invariant, access to the
current integer and equivalence to the source halt predicate.
[`ChargedTwins`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedTwins.lean)
proves the paired example.

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_charged_route.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_route
```

The tests check the geometry on synthetic trains. The slower native
replay requests a set of raw windows once, then lets the observer query
the cache. The table and input are used to plan those windows and to
check answers. The observer receives only the dimensions and a cell
lookup.

The probes still use external motion and unbounded separations. This
construction does not prove that Rule 30 places those probes autonomously,
or that a fixed local pattern recognizes halting. Even the changed-payment
example leaves open whether a simpler moving threshold with program-specific
motion could reproduce the sampled bits.
