# A finite test for the western courier preparation

[Resume](../post_resume/README.md) uses a different number
of relay hops at each visit. **No eventually periodic western exterior
can supply all the finite launch bands used by that construction.**
In fact every candidate exterior misses at least one of a pair of
prescribed cells at every sufficiently late visit. This rules out
preserving those bands. The possibility of a different preparation
giving the same receipts remains open.

## The first difference

At a launch with k hops, let s = 160 + k. Sites s to s+4 carry 01u0b.
Use j for a site relative to s. The western supply for j < 0 consists of
k copies of the unpadded courier followed by the stationary receiver.
The [endless courier](../../../Rule30/TrackChimeCourier.lean) instead keeps
relaying. Its western exterior is eventually periodic.

[Witness](../../../Rule30/DoubleRelayBobbinTrackPostSeamWitness.lean) gives
both preparations the same 01100 aperture at k = 0. At tick 18,958
the raw bit at −1,044 is high for the receiver and low for the
endless courier. Its initial cone forces a discrepancy at one of the
20,002 sites immediately west of the aperture. Let δ be the rightmost
such site. The proof defines δ by bounded search.
[Exact](../../../Rule30/DoubleRelayBobbinTrackPostSeamExact.lean) identifies
**δ = −15,564** by comparing the six cells at the junction of the
receiver and the continuing courier.

Each hop takes 64,360 ticks and moves the aperture one cell west.
[Trace](../../../Rule30/DoubleRelayBobbinTrackPostSeamTrace.lean) shows the
rightmost difference is exactly j = −64,361 k + δ for every k.
The preparations agree on the first 64,361 k sites by construction.
The rest follows from Rule 30 being permutive in its left input.
A rightmost difference advances one cell east at each tick, and the
two terminal rows are known after 64,360 k ticks.

## Two samples and a bound

Let q > 0 and a be the period and preperiod of the endless courier.
For a proposed initial western exterior of period p > 0, take two
sites at launch, s+j and s+j+pq. As soon as a+pq ≤ 64,361 k the
second lies strictly inside the match with the endless courier.
The courier would give the same value at both sites. The required
receiver supply gives **different** values.

[Pair](../../../Rule30/DoubleRelayBobbinTrackPostSeamPair.lean) pulls this
difference back through a launch at time t. For some initial site i,

    s+j−t ≤ i,    i+p ≤ s+j+t+pq,    x(i) ≠ x(i+p).

This statement only needs the two samples. It imposes no condition
on any other cell, the mask, or the computation after launch.

[Band](../../../Rule30/DoubleRelayBobbinTrackPostSeamBand.lean) checks that
−64,361 k − 20,002 ≤ j < 0 lies in the finite cone that each Resume
record preserves. Every launch in the limiting row has this entire
band. In round n, k ≥ n and t ≤ 2k+126.
[Result](../../../Rule30/DoubleRelayBobbinTrackPostSeamResult.lean) proves
that a candidate with preperiod b producing the two samples must pay

    64,358 k ≤ 285 + a + b + pq.

Thus any fixed b,p fail at all sufficiently late rounds. The theorems
`Seam.aperiodic`, `infinite`, and `concrete` apply directly to the
Resume row, including continuations for nonhalting inputs.

## Raw checks

[Replay](double_relay_bobbin_track_post_seam.py) uses one extra courier
block to supply the relevant part of the endless suffix. It measures
δ = −15,564 for k = 0, 1, 2. The Lean bound above only needs
−20,002 ≤ δ < 0. The three measurements compare ordinary Rule 30
evolutions with no intervention.

For a separate causal check take the small Resume fixture 101.
At tick 181, the aperture at 161 is 01101. Toggling the single
**initial** cell −79,945 changes site −79,764 from 1 to 0 at launch.
From that site through the whole aperture the resulting row agrees
with the longer preparation. Every earlier command reading survives.
This one edit tests the advancing boundary. It does not replace all
cells to its west or claim to switch the eventual receipt.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostSeamResult
make orbit_fast preload_fast
python3 -m research double_relay_bobbin_track_post_seam
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_seam.py -v
```

## A bit that marks the preparation

[Column](../../../Rule30/DoubleRelayBobbinTrackPostSeamColumn.lean) traces this
difference to site −884. At tick receipt + 14,520 the raw value is one,
regardless of the payload or the permit. It is the first difference
from the continuing courier on this column. Relative to the station's
arrival the offset is 14,038 ticks. Thus a single high here identifies
the required departure from that particular baseline. It cannot
distinguish a high payload from a low one.

For every Resume appointment, [Edit](../../../Rule30/DoubleRelayBobbinTrackPostSeamEdit.lean)
toggles the initial site −15,404 − receipt. That clears this high and
preserves every earlier reading from −884 eastward, including all
moving probes through the tested command.
