# Repeated dispatch of generated digits on a single orbit

[Script.selected](../../../Rule30/DoubleRelayBobbinTrackPostResult.lean)
takes a two-counter program and input. One Rule 30 row carries all ranks
of the fixed eight-rule interpreter and sends an unbounded subsequence
of generated digits back west. At the selected receipts, **one raw bit
at site 164** reports the result. A positive receipt exists arbitrarily
late iff the two-counter program halts. Site −884 supplies retries.
All these sites and readings refer to one orbit from time zero.

**The installation has an unbounded, externally prepared western side.**
The observer still needs selected times, and each dispatch is permitted
by two earlier moving reads used in preparing the initial row. Arbitrary
ticks outside the designated windows are unclassified. This is a sparse
communication result. A finite-input autonomous halt alarm remains open.

## Why the second flight is possible

The [single-flight construction](../post/README.md)
changes the western rays that the moving reader needs for later ranks.
The terminal station solves the resulting clock problem. Once reached at
E, it has a [cycling register](../../track_chime/cycle/README.md) with R = 17,036
ticks per step. Both a low and a high keep it changing.

* For any proposed moving period p ≥ 2R, test the initial row from
  ray −p−2R−E eastwards. Agreement would propagate to time E on rays
  from −p−2R eastwards. That contradicts the register change.
  [Resume](../../../Rule30/DoubleRelayBobbinTrackPostResume.lean) supplies
  finite clock taps of every rank on the original row.
* The [moving reader](../../../Rule30/DoubleRelayBobbinTrackPostRoute.lean)
  accounts for the polarity and distance of each tap. The additional
  full turns preserve the phase modulo 35. Dates and sites both
  [increase strictly](../../../Rule30/DoubleRelayBobbinTrackPostOrder.lean).
  The literal eastern input starts at 38.
* Mount the next [dispatch](../../../Rule30/DoubleRelayBobbinTrackPostInstall.lean)
  strictly west of the entire previous record's light cone. Earlier
  tap positions and dates survive. After this new flight the stationary
  register again provides every tap needed for another flight.

## What the gate actually uses

At selected rank i, write T and A for the command time and site.
At T the [physical aperture](../../../Rule30/DoubleRelayBobbinTrackPostMask.lean)
from A−4 to A reads 01u0b. Here b is the actual generated digit.
The permit u at A−2 is the conjunction of the two earlier raw moving
reads at ranks i−20 and i−10. It is computed at installation, using
strictly earlier reads. The final row gives the same two readings.
Each b traces back to its [earlier producing high](../../../Rule30/DoubleRelayBobbinTrackPostLimit.lean).

The [first gate](../../../Rule30/DoubleRelayBobbinTrackPostMaskRun.lean) forms
u AND b. It reaches site 164 after 64,360 (A−164) ticks. Let E be
482 ticks later. In round n, the [16-sample test at −884](../../../Rule30/DoubleRelayBobbinTrackPostJudge.lean)
is classified at every start from E through E+36,181+68,144 n.

* A low gives a wholly quiet window.
* A high matches exactly at E+36,181+68,144 m for 0 ≤ m ≤ n.
* For a positive result, flipping either (T,A) or (T,A−2) alone
  turns the receipt low and silences the entire window.

## Rank selection and finite histories

The [calendar](../../../Rule30/DoubleRelayBobbinTrackPostBatch.lean) uses just
the two lengths |P| and |w| and the round number. A conservative
[deadline](../../../Rule30/DoubleRelayBobbinTrackPostCost.lean) accounts for
all possible previous head values. No branch or tested bit chooses a
later rank. Rank i in round n is congruent to n modulo 40. After a halt
one of the forty trial classes therefore reports in every sufficiently
late cycle. Before a halt the actual three-high condition is necessary.

Every finite number of rounds has one finite patch with an ultimately
periodic left tail and blank right tail. [Histories](../../../Rule30/DoubleRelayBobbinTrackPostResult.lean)
proves that every site from −884 eastwards agrees with the infinite
installation at every tick through the final requested window, including
its last probe. The infinite row takes any site j from the finite board
of round max(0,−j). No common western period has been proved.

## Reproduce

The [small raw checks](double_relay_bobbin_track_post_resume.py)
use one Quiet flight and ranks 2 and 3 to qualify rank 4 or 5.
They cover all four input pairs and both one-cell edits on each pair.
For the high case at (181,165), the two matches start at 101204 and
169348. Either edit at 163 or 165 removes both. Only the arithmetic
of the large calendar is executed in Python. At input lengths 3 and 1
the first two ranks are 40 and a 5,354-bit integer.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostResult
make orbit_fast preload_fast
python -m research double_relay_bobbin_track_post_resume
python -m unittest discover -s tests -p test_double_relay_bobbin_track_post_resume.py -v
```
