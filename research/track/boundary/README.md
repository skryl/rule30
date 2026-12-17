# When a proposed eight-phase connection can be ruled out

The [receiver](../../forward_loom/b75_diagonal/README.md) listens at site 17. The
[echo contract](../echo/README.md) would give it a copy of every genuine
high, in order, with possible losses and duplicates. A necessary
condition now follows without assuming the receiver cycles through
different states on every return.

## A finite rejection test

Let R = 35 × 2²⁰. Take an armed receiver. Assume that at some positive
time p the row from ray d eastward is identical to the initial row
after adjusting for the movement by p sites. This is the eastern header
condition used by the moving clock. Compare the p-step moving frame
with the initial row on rays from d down to −2p−R.

* If all these comparisons agree, a correctly supplied receiver must
  report a genuine halt at a starting tick strictly below 2p+R.
* If this finite interval is quiet and the comparisons agree, this
  installation cannot supply the receiver, even allowing 142 losses
  out of every 143 copies.
* If any comparison differs, this test alone gives no verdict.

The interval can be enormous. The test checks proposed physical
installations under the two half-line conditions. [The packed
implementation](track_boundary.py) only performs the finite comparison.

## Why this works

[The finite test](../../../Rule30/TrackBoundaryTest.lean) uses left permutivity.
If a rightmost disagreement existed farther west, it would move east
by R sites after R ticks. Both compared rows return on that region,
so this would contradict rightmostness.

[A global moving period](../../../Rule30/TrackBoundaryResult.lean) forces every
fixed site a to repeat after R ticks once t ≥ 2p+a. Reduce t modulo p,
move the observation to the west, then use the returned western
half-line. Consequently an occurrence of the [fixed alarm](../../../Rule30/TrackBoundaryAlarm.lean)
at site −884 can always be reduced to a starting time below 2p+R.

[On every nonhalting computation](../../../Rule30/TrackBoundarySupply.lean)
the queue must keep producing highs, since a string of lows shortens
the remaining tape. At least one copy of each high reaches the supplied
receiver. All possible high slots are even. A shift by 35 slots must
therefore change the data bit at arbitrarily late times. This rules
out every global moving period, and provides moving clock taps of
every rank when an eastern header is present.

[An explicit counterexample](../../../Rule30/TrackBoundaryExample.lean)
ends an alternating western half-line in a high at site zero, followed
by zeros. The western control returns after one tick, yet the entire
moving frame returns after two. A returning controller alone does
not guarantee fresh taps.

The unresolved step is to produce the required data at site 17 by
Rule 30 evolution from a fixed encoding. The proof assumes this
supply only to derive necessary conditions for candidate encodings.

```sh
lake build Rule30.TrackBoundarySupply
python -m unittest discover -s tests -p test_track_boundary.py
```
