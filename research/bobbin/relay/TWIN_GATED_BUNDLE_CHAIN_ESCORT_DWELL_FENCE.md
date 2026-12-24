# Why the reader cannot find the end of this return locally

On the [five-direction route](TWIN_GATED_BUNDLE_CHAIN_ESCORT_DWELL.md),
the observer has to leave a straight path at one particular stride.
Taking the wrong turn can produce a false halt on a nonhalting
orbit. Can a finite controller learn the turn from cells along
the way?

**On this return path, no fixed finite-state test with a bounded
view can select the right turn on every visit.** The result holds
on one explicit nonhalting input to the fixed interpreter. It also
holds on one four-label example. It permits a fresh initial state
each time the return starts.

This differs from the [earlier bound near the reference line](TWIN_GATED_BUNDLE_CHAIN_SPINE_ATLAS_WATCH.md).
Here the reader follows the actual approach from the instruction,
including the long part far from the reference. The result leaves
open a different route, a different physical encoding or a signal
outside the region examined.

## What the sensor may inspect

The first return candidate has index m = 21. A stride takes 370,260
ticks and moves 173,088 cells west. At each candidate give the sensor
a packet of 370,260 rows. For offset u starting at zero, include
every site from minus infinity through

```text
candidate site + r + u.
```

This includes all sites any causal reader within margin r of the
candidate could reach during that stride. The sensor may even look
ahead through the whole packet before deciding what to do at the
candidate. Its decision and state update may be arbitrary functions
of the packet and its current state. It has no separate date,
absolute coordinate or reference signal.

For radix d, current argument j and delay w the intended turn is

```text
B = 24000 d (d + 1)
m = 42 B j + (B − 20) w.
```

The **first** positive decision must occur at exactly that m.

## A growing interval of intact program cells

Set

```text
K = floor((r + 740520) / 543348) + 1
H = 12343 K
P = 1008000 d².
```

From m = H onward the entire packet repeats after P strides.

1. At candidate m the available front has 40 w + 2 m units. Consider
   the frame K places earlier. Reading that frame at the very same
   tick costs 24,672 K additional units and loses 14 K of frame
   gain. The available 2 m alone pays for both.
2. The earlier frame therefore still shows the periodic stock.
   This proves agreement at m and m + P from the west through
   543,348 K − 1 cells east of the candidate. The shift by P
   restores the same program phase.
3. A site at offset r + u after u ticks needs at most r + 2 u
   sites to the east on its initial row. The choice of K covers
   every such cone. No condition on the later wake is needed.

## How many states would suffice?

If a controller has n states, its first positive decision must
occur at **m < H + n P**, if it ever occurs. Among n + 1 starts
spaced P apart from H, two states agree. Their entire future input
is the same. Any later first report would have occurred earlier.

For a concrete bound, even r as large as 40,000,000 d j still
requires **more than j states**. The compiled argument more than
doubles on each live step. At visit k starting with input i, at
least one more than 2^k i states are therefore necessary. This is
a bound on states, corresponding to a linearly growing number of
bits in k.

The four-label example begins with j = 576 and w = 1,452. Its
first return ends at m = 369,273,570,960. For r at most 346,175,
H = 24,686 and P = 580,608,000. Already this one visit requires
**at least 637 states** in the packet model.

A controller can still use a periodic cue **after** some other
mechanism has enabled it near the intended turn. The unresolved
part is how to supply that enable signal without an external clock
or a second unbounded search.

## Check the proof

* [Unspent stock](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceFace.lean) and
  [all sites through the next stride](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFencePacket.lean)
* [Repeated states](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFencePump.lean) and
  [first report](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceFirst.lean)
* [Unbounded genuine returns](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceEscape.lean),
  [margin versus states](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceBudget.lean) and
  [growth by visit number](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceSteps.lean)
* [Two fixed divergent examples](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceExamples.lean)
  and [independent arithmetic checks](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_dwell.py)

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceExamples
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_escort_dwell
```

The size and timing checks use integer arithmetic. The statements
about the infinite Rule 30 orbits are proved in Lean.
