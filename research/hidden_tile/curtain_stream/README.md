# Infinite comparison streams and recurring false alarms

The [finite comparison station](../curtain/README.md) extends to
a supplied infinite sequence of queries. Its 171-site detector
fires exactly when some word has fewer ones than its threshold.
The row evolves by ordinary Rule 30 at every site. The construction
uses no future boundary interventions.

An unrestricted sequence can carry infinitely much information in
the western tail. An **ultimately periodic** sequence has a finite
encoding between periodic tails. A fixed pair of tails works for
every replacement of the first word by one of the same length,
with fixed threshold and fixed continuation. The left period can
depend on that continuation and on the first length and threshold.
The construction does not generate the next query from earlier
answers.

## How the infinite installation works

One stage of the [inverse installation](../../../Rule30/HiddenTileCurtainLimit.lean)
at site i reads the following stage only at sites j ≥ i + 1.
Consequently a prefix of max(0, −i) + 1 queries determines each
site. [Stream.machine](../../../Rule30/HiddenTileCurtainStream.lean) relates
this row to the supplied stream. A passed comparison gives the
next stream state. A shortfall gives a report, with exact first
time in `Stream.arrivalTime`.

For a repeated query suffix starting at indices k and n with k < n,
let D be the time budget through the first n stages. Even if a
shortfall prevents a handoff at the station, [Stream.distant](../../../Rule30/HiddenTileCurtainFar.lean)
shows that the western region at sites i < −2D unrolls to the
prescribed n-th state. An analogous statement holds at k. This
equality far west makes each sufficiently distant site a function
of its next 2D neighbors to the east. Two matching windows therefore
give a [spatial period](../../../Rule30/HiddenTileCurtainPeriod.lean).
Both the period and the additional offset west of −3D − 1 are
bounded by 2^(2D).

[Stream.seed](../../../Rule30/HiddenTileCurtainSeed.lean) specifies a bounded
search for matching windows and gives a finite patch with that
western period and the usual 26-bit eastern period. The search
bound is impractical. [Stream.independent](../../../Rule30/HiddenTileCurtainPreview.lean)
proves that each bit of the first word replaces its own 8280-site
packet in this encoding and leaves every other site unchanged.

## A recurring example

Take four-bit words with threshold two, continuing forever with
`0101`. One stage lasts 84665 ticks. The first handoff uses the
50932-tick comparison clock followed by 33733 ticks of recovery.

[Decoy.station](../../../Rule30/HiddenTileCurtainLoop.lean) uses a single
pair of fixed periodic backgrounds and four independent input
slots. For an initial word with h ones the following hold.

* If h < 2, the first full report is at tick 49436 + 1326h.
* If h ≥ 2, the 171-site detector stays silent forever. At every
  tick 84665n + 77888 with n ≥ 0, the 13 sites −12 through 0
  contain `0010101101010`, exactly the short detector pattern.

These recurring pulses are part of the actual reload. A [checked
history](../../../Rule30/HiddenTileCurtainDecoy.lean) of the eastern strip
and [backwards uniqueness](../../../Rule30/HiddenTileCurtainWitness.lean)
locate a pulse 6777 ticks before completion. The [guard proof](../../../Rule30/HiddenTileCurtainShort.lean)
forces the necessary first thirteen short pieces for this length.

More generally, for an arbitrary supplied stream of four-bit words
at threshold two, [Decoy.later](../../../Rule30/HiddenTileCurtainTrain.lean)
proves a narrow pulse in every preceding passed stage and the first
full report at 84665N + 49436 + 1326h if stage N is the first
shortfall and has h ones. Hence arbitrarily many genuine narrow
pulses can precede the first full report.

## Exact finite previews

[Stream.replay](../../../Rule30/HiddenTileCurtainPreview.lean) shows that
installing the first N + 1 queries with a terminal stripe suffices
to reproduce every detector tick through N stages, including the
last boundary tick. This follows by light-cone agreement with
the periodic seed. The [replay](hidden_tile_curtain_stream.py)
uses this finite preview to avoid constructing the enormous western
period. Its check counts the input bits only after installation.

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research hidden_tile_curtain_stream 0101
python3 -m research hidden_tile_curtain_stream 0101 0001
python3 -m unittest discover -s tests -p 'test_hidden_tile_curtain_stream.py'
~~~

| Prefix | Last sampled tick | Narrow hits through first report or end | First full report |
| --- | --- | --- | --- |
| 0101 | 84665 | 77888 | none |
| 0101, 0001 | 169330 | 77888, 135427 | 135427 |
