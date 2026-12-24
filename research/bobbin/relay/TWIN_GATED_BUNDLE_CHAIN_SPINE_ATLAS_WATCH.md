# Why a wider view of the return line cannot select visits

The [one-reader interpreter](TWIN_GATED_BUNDLE_CHAIN_SPINE.md)
steers away from one reference line, reads its command and returns.
There are [other valid starts](TWIN_GATED_BUNDLE_CHAIN_SPINE_ATLAS.md)
all along the line. Can Rule 30 mark just the visits of the intended
run near the line?

**No finite-state watcher confined to this region can recognize the
genuine starts, even on one fixed nonhalting input.** The watcher
may see every site to the west and any fixed margin to the east,
at every tick. It can remember a finite state between visits and
test a whole block of observations at once.

The theorem applies to the return line of this encoding. It leaves
open a signal far enough to the east or an encoding on a different
background. The original moving probe uses an unbounded excursion
and is outside the restriction.

## What the watcher gets

Let G be the frame width and d the machine radix. Define

```text
C = 8229 G − 2
T = 15 C d
W = 181116 G d
P(k) = (T k, W k)    in (tick, ray) coordinates.
```

The reference site at P(k) is 408 + (T−W)k. For a chosen margin
r ≥ 0, packet k contains the following literal Rule 30 cells.

```text
tick = T k + u                for every 0 ≤ u < T
site = 408 + (T−W)k + r − z   for every z ≥ 0
```

This includes a width-r neighborhood of the drifting line throughout
the stride because the line moves west. The packet also includes the
complete western half-line at the same dates. Each packet uses the
same relative coordinates. [Atlas.physical](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasWatch.lean)
relates them directly to the two-sided run.

## A uniform cutoff

Put m = 2 + floor(r/W) and K = (C+1)m. **All packets k ≥ K are
identical, across all inputs to this same table.** There can be
considerable variation inside each packet.

1. At P(k−m), the front has d(i+k−m) pulses available, where i is
   the original argument. Waiting for the remaining m strides costs
   C d m pulses. At k ≥ K the front can pay that amount even if
   i = 0.
2. During this wait the western program remains intact in the
   frame moving east at one cell per tick. At P(k) it therefore
   reaches through relative site 407 + W m. This is the same
   literal half-line for all the indicated blocks and inputs.
3. The margin inequality r + T < W m covers every backward light
   cone needed for the next packet. Ordinary Rule 30 gives the
   same packet at each of these dates.

[Pulse budget](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasStripe.lean)
· [Margin](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasMargin.lean)
· [Full cone](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasCone.lean)

## Two consequences

A deterministic watcher with n states has an explicit horizon.
If it ever reports, it reports in a block **k < K+n**. Every
report at or beyond K+n must repeat within the next n blocks. The
proof uses a repeated state among n+1 consecutive block starts
after K. The test and update can be arbitrary functions of the state
and packet. If those functions inspect only finitely many computably
chosen samples, the horizon gives a terminating test for reachability.
A predicate of an infinite half-line need not itself be decidable.

For d = 4314 and G = 1,191,078,146 the stride is 634,247,433,324,684,720
ticks. For r smaller than W, K is 19,602,764,126,866. These bounds
are sufficient and may be very far from optimal.

In contrast, for any nonhalting run, the genuine return positions
have unbounded gaps. An active argument j satisfies

```text
d next(j) > d j + j.
```

The successive arguments grow by at least one, so for any proposed n
there are arbitrarily late genuine starts with no next genuine start
within n blocks. A watcher that accepts all and only the genuine starts
would violate the repetition bound. [Atlas.fixed](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasReject.lean)
makes this contradiction explicit for the fixed interpreter and the
diverging input of Example 3. It needs no assumption about
undecidability.

[Finite states](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasSensor.lean)
· [Horizon](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasDeadline.lean)
· [Growth](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasGap.lean)

## Reproduce

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasReject
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_spine_atlas_watch
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_spine_atlas_watch
```

The [native replay](bobbin_relay_rail_twin_gated_bundle_chain_spine_atlas_watch.py) checks
the first three positions on the small table of the
[false stop example](TWIN_GATED_BUNDLE_CHAIN_SPINE_ATLAS.md). At
ticks 0, 1,481,160 and 2,962,320 the 1,024 cells ending at relative
site 407 agree. At phases 0, 1, 15 and 67 the first differences
between the skipped and selected positions occur 44, 45, 36 and
15 cells east of relative site 408. These early differences are
consistent with eventual packet equality. The replay does not run
to the large cutoff.
