# A moving boundary reproduces the four-contact computation

The [charged return](TWIN_GATED_BUNDLE_CHAIN_CHARGED_ROUTE.md) has a
program-independent reader. Changing a physical payment changes the
halt result. How much of the computation has to be done by Rule 30?

**The reader works on a solid half-line of ones.** Its eastern end
waits or moves one site west per tick. The sequence of waits and
moves repeats with a fixed period. The program selects this sequence.
Each input merely translates it in space and time.

The [Lean theorem `fixed`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallVerdict.lean)
uses one periodic motion for all programs and inputs of the
[719-label interpreter](TWIN_GATED_BUNDLE_CHAIN_CHARGED_COUNTER.md).
The Rule 30 run and the moving boundary give the very same visit
coordinates and the same report at every instruction, including in
infinite computations. The contacts and unbounded probe separations
can account for the computation. This limitation concerns the reader.
There is no conclusion about other Rule 30 constructions.

## Where the threshold has to pass

Use the light-ray coordinate `w=t+408−x` at time t and site x.
Let G be the common width and i the initial integer. Put
`S=2G+1`. In slot q the one-based punch is
`p = 1 + record[q mod 2d]`, so `1 ≤ p ≤ G`.

For each ray below the instant of the first low is known in the
[physical row](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedCells.lean).
Subtract the input delay `15Si` from the tick.

| Point | Ray | Adjusted tick |
|---|---:|---:|
| Slot start | 45279Gq | 30855Gq |
| Opcode or payment | 45279Gq + 23483G | 30855Gq + 15990G + 15p |
| Next start | 45279G(q+1) | 30855G(q+1) |

Join consecutive points with a path moving either one or two ray
units per tick. In ordinary coordinates that means waiting or
stepping one site west. Light every site strictly west of the path.
In each interval, take the faster steps first. They number
`7493G−15p` before the middle point and `6931G+15p` after it.
Their sum is independent of the program.

* [Slot](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallSlot.lean) checks the lengths and slopes.
  [Move](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallMove.lean) joins the slots through all
  integer dates, including negative phases for large inputs.
  [View](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallView.lean) proves that the endpoint
  moves west by `14424G·2d` sites every `30855G·2d` ticks.
* [Cells](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallCells.lean) matches all the raw queries
  through the first low of each scan. Later cells on that same scan
  can disagree. [Protocol](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallProtocol.lean) proves
  that the observer never needs them.
* [Return](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallReturn.lean) shows that a contact
  translating by R complete slots and z pulse delays changes the phase
  as required when R is a multiple of 2d and `z+Sn=Si+GR`.
  These are exactly the identities for the successor n.
* [Visit](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallVisit.lean) uses the same four meetings
  over either field. [Verdict](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallVerdict.lean)
  proves both directions of the correspondence, including all alarm
  tests. No computation of n is needed to generate the moving wall.

## Independent checks

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallVerdict
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged_wall
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_charged_wall
```

The [replay](bobbin_relay_rail_twin_gated_bundle_chain_charged_wall.py) uses the wall to
generate all requested points, then runs the same reader again from
the corresponding Rule 30 cells. The [tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_charged_wall.py)
also check two entire motion periods, translated inputs, and successive
returns on growing, looping and terminating examples.

For the two payments in the [paired experiment](TWIN_GATED_BUNDLE_CHAIN_CHARGED_ROUTE.md),
the AVX-512 replay matched all seven requests through tick 1,051,335
for payment zero and all nine through tick 2,285,535 for payment one.
The boundary alone reproduced the negative and positive reports,
respectively. These finite comparisons check the code independently
of the Lean argument.
