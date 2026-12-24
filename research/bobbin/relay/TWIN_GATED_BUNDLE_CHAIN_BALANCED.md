# A physical correction for the residue

The [earlier collision reader](TWIN_GATED_BUNDLE_CHAIN_CHARGED_DUAL_COLLISION.md)
counted its first scan modulo the table dimension `d` and used this
phase to choose a lane and a sampling offset. Here the row itself
supplies the correction. The probe follows the same first scan for
every `d` at a given slot width. It neither tracks a phase nor
computes a remainder. The finite patch carries the **unscaled** input
`i`, independent of program, dimension and slot width.

## A load that controls a later payment

Write `i = d·q + r`, where line `r` requests `n = a·q + b`.
A stop uses `a = d` and `b = r` for a passive continuation. Choose
a fixed width `G ≥ d` large enough for the following four slots per
line. Each slot occupies `2G` records, with a total preset of `G`.

| Slot | Presets (all others zero) | Front gain |
|---|---|---:|
| Opcode | `G` at `a+1`, or at 0 to stop | `G` |
| Correction | `h = a·r+1` at 0 and `G−h` at 1 | `2G−h` |
| Payment | `G` at 0 if `b=0`, otherwise at `d·(b−1)+1` | `G` |
| Restoration | `G+1−h` at 0 and `h−1` at 1 | `G−1+h` |

The correction loads a positive rear. The second preset arrives while
the rear is occupied. Its length counts toward the duration of the
slot, but it does not reload the register. The front therefore earns
a variable amount during a fixed interval. This physically changes
the payment scan on the same orbit. Restoration balances the change.
Each frame leaves the rear empty, advances the front by `E = 5G−1`
and takes exactly `123360G` ticks on `181116G` rays. The western
background repeats after `181116Gd` sites.

[Slot proofs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalanced.lean) ·
[Occupied rear](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedAdjust.lean) ·
[Four-slot frame](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFrame.lean) ·
[Restoration](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedMove.lean)

## Steering without a residue register

Use coordinates `(tick, ray)`, so the actual site is `tick+408−ray`.
Let `B(k,z) = (123360Gk+15z, 181116Gk)`. The first low along
`B(k,(E+1)k)` occurs at frame `i`. From there the probe hops
`(15990G, 23483G)`, then steps by `(15,0)` to the first low.
An opcode distance of one signals a stop. Other distances give
`a` by subtracting two.

A marker contact selects the payment point in frame `(d+1)i`,
which has the same physical line as frame `i`. Here `i` labels
the contact in the proof. It is never handed to the probe. The
front plus the zero-rear credit at this point equals

```
(E·(d+1)+1−a)·i + (3G+1−d) + d·(a·q + max(b,1)).
```

The correction has supplied the term `−a·r` in this equality.
The only variable coefficient needed on the path is the bounded
opcode. The same 195-ray guard handles ordinary pulses and both
terminal signs. Consecutive samples give `10` to continue, `01`
to release and `11` to delay release by `15d` ticks. From the
payment contact the resulting release is exactly `(16+15d·(n+1),15)`.

[First scan](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFront.lean) ·
[Payment identity](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedBill.lean) ·
[Guard output](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedRaw.lean) ·
[Contact](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedTrack.lean) ·
[Local steps](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedLaunch.lean) ·
[Successor](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedScan.lean)

All formulas above hold for every supported input by Lean proofs.
The marker bank and contact tests are still external. Their growing
separations are significant, and an autonomous local halt signal
is still missing.

## Independent replay

With `G=3`, `d=2` and input zero, the two constant payments
0 and 1 have identical reads through tick 248,776. The respective
pairs at ticks 248,805 and 248,806 are `01` and `11`. The release
ticks differ by 30. Two further native runs exercise a nonzero
residue correction and a positive quotient. The unit tests also
check the two-slot correction and restoration against an independent
rear simulation and compare the contact scheduler against 360
arithmetic cases. The large counter interpreter is outside this
finite replay.

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_balanced.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced
```
