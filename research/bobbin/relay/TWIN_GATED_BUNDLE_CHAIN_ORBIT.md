# One finite input, indefinitely many comparisons

The [finite chain](TWIN_GATED_BUNDLE_CHAIN_PROOF.md) needed 21,796 extra
cells of initial patch for every additional test. The new encoder takes
only two natural numbers `i,j`. A single orbit supplies **all** stages.
Neither its initial row nor its sampling schedule takes a runtime limit.

At stage `r = 0,1,2,…`, read one bit at

```
tick = 780 + 14865 r
site =  68 −  6931 r
```

If `i < j` the first low occurs at stage `i`. If `i ≥ j` all the bits
are high. On each successful debit before a refusal, a second bit 16
ticks later and 15 sites east reports whether `i − min(j,r+1)` is zero.
This tests an ordinary inequality. No universal halt predicate is known.

## What is stored

There are two useful interpretations of the same physical counts.

* Relative to the debit clock, the front loses a unit at each stage
  until the rear dries up or a debit is refused.
* Relative to a second clock the pair is always nonnegative. Its initial
  state is `(i,j)`. A positive rear loses one and leaves the front alone.
  A zero rear stays zero and increments the front. At stage `r` the pair is
  `(i + max(0,r−j), max(0,j−r))`. This law continues after a refusal.
  In particular the first count grows without bound on **each** orbit.

For this second interpretation, sample consecutive `z = 0,1,…` at
`(780 + 14850 r + 15 z, 68 − 6946 r + 15 z)` in tick and site order.
The first low gives the **next** front value. Five ticks later and six
sites east, the marker is high exactly when the **current** rear is
positive. Subtract one from the next front on a low marker to recover
the current front. The number of consecutive high markers starting at
the current stage gives the rear. This read can require arbitrarily many
later stages. The comparison above only needs the single scheduled bit.

## Why one row suffices

A stage of the finite construction adds 2,715 ticks of initial phase.
Undo that shift and place its first port at the same site. On the
earlier rays the alignments at consecutive depths agree exactly. Each
cell of the aligned tape is therefore specified by a finite prefix.
Moving-frame Rule 30 reads only earlier or equal ray indices, so all
later observations in that prefix agree too.

The remaining issue is periodicity. At the aligned entrance a stage
has one of two literal 21,796-cell records, chosen by the rear sign.
A complete 15-tick pulse restores either record and reaches its far end
with the same phase. There are enough pulses to absorb the entire
initial bias and the accumulated shifts at every depth. This identifies
the infinite tape by a finite formula.

```
west                                                                  east
… [zero][zero]  [positive] … [positive]  [finite front prefix]  000…
                └──── j whole records ──┘ └── begins at x=408
```

The zero records extend west from site `407−21796j` on one fixed
absolute phase. The east is blank past `13094 + 293200 max(i,j)`.
The finite prefix is computed by the input compiler. All later cells
are produced by Rule 30 alone.

This also identifies a limitation. The initial unary block already
specifies which stages have a positive rear. The front cannot yet
change when that rear is refilled. A programmable return from a
computed branch into the next control record is still missing.

## Verification

The [uniform theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitShared.lean)
combines the fixed backgrounds, register invariant, exact first refusal
and single-cell detector. Its ingredients include the
[aligned prefixes](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitLimit.lean),
[restoration across joins](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitBlock.lean),
[explicit row](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitRow.lean),
[comparison](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitResult.lean)
and [unique decoding](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitDecode.lean).

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitShared
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_orbit 1 6
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_orbit
```

The [replay](bobbin_relay_rail_twin_gated_bundle_chain_orbit.py) uses
the smaller examples in `Orbit.examples`. The last CLI argument limits
only the report. At tick 15,645 and site −6,863 the row for `(1,1)`
is high and the row for `(1,2)` is low. Direct AVX-512 sampling checked
six successive stages for each and four for `(0,0)`. The regression tests
also compare the full 36,507-cell overlap with the separately compiled
finite chain and replay the first two stages in Python.
