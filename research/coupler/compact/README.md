# Exactly when Wicket can wait forever

[Lookout](../../flare/lookout/README.md) · [Wicket](../wicket/README.md) ·
[TrackFront](../../track/front_cases/README.md)

For the phase-two stationary latch in its returning state, the
following three conditions are equivalent.

1. Some initial eastern continuation keeps the gate quiet forever.
2. For every number of visits, some finite patch with a blank
   eastern tail survives that many visits.
3. For every width n ≥ 6 there is a cycle lasting at most 2ⁿ visits
   in the finite strip described below.

The initial continuation in the first condition can be arbitrary.
An infinite survivor obtained by compactness may require a
nonperiodic eastern tail. The second condition does not require
the surviving patches to fire later.

**If every continuation eventually fires, all of them fire within
one common finite bound.** One failed width n proves that a low
appears among visits 0 through 2ⁿ−1 for every initially ready row.

## The finite test

Keep n sites starting at the gate and the Flare background to their
west. A visit is one eleven-tick round. Require a high at the fourth
site at the start of each round. Each ordinary tick permits a new
choice of the bit immediately east of the strip. Update by Rule 30
on the strip and check compatibility with the western background.
Close the cycle by requiring the same n internal bits after the
last visit.

For necessity, any 2ⁿ consecutive successful visits put two identical
n-bit words among the 2ⁿ+1 endpoints. Their intervening ordinary
ticks give a [finite chart](../../../Rule30/CouplerCompactTable.lean).

For sufficiency, repeat a chart and keep only the first row. The
real orbit agrees with the chart wherever the entire past cone
stays inside. Wider charts give longer [ordinary runs](../../../Rule30/CouplerCompactReplay.lean).
The charts do not need to agree with one another. Among all
initial rows allowing arbitrarily long survival, choose each
successive bit so the resulting prefix still permits arbitrarily
long survival. A low in this [limit](../../../Rule30/CouplerCompactLimit.lean)
would already occur on some finite prefix.

## A 22-tick chart

The [checked witness](../../../Rule30/CouplerCompactWitness.lean) has 198
internal sites. Two visits restore that width under suitable eastern
choices. On ordinary autonomous rows, **every** continuation of
the initial 198 bits survives the first 18 visits. The first word
packed low site first, with leading zero padding to width 198, is

```
0x66e9b4b03080049a8f0c0af288fab3a5382c4d9d70b7f88a
```

Only a single width is certified here. Existence at unbounded
widths remains open.

[Main results](../../../Rule30/CouplerCompactResult.lean) ·
[Locality](../../../Rule30/CouplerCompact.lean) ·
[Extraction](../../../Rule30/CouplerCompactCycle.lean) ·
[Packed checks](../../../Rule30/CouplerCompactWord.lean)

```sh
lake build Rule30.CouplerCompactWitness
python3 -m unittest discover -s tests -p test_coupler_compact.py
```
