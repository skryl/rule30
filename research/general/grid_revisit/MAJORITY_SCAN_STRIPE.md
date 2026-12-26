# A limit on the alternating-strip receiver

The [weighted oscillator](MAJORITY_SCAN.md) cannot supply the
[stationary strip receiver](../../../Rule30/SuccinctWestCubeBreakStripe.lean)
directly from either member of its first broken pair. This holds for
all positive counts with a low marker and enough retained memory to
see the first break.

The receiver requires a wrong cell followed immediately to the east
by at least 45 consecutive cells of an alternating stripe. Such a
strip would turn the wrong cell into an occurrence of the fixed
11-site word `00101010101` at the station. Other routes to this or
another stationary detector remain open.

## Coordinates and bound

Let J be the first changed memory offset and let t = 1 + ⌊J/2⌋.
The broken step goes from relative time t to t+1. Let p be the
western site of the resulting pair at t+1. After another d ticks
the two eastbound rays pass through p+d and p+d+1.

| Case | Delays d at which both rays fail the 45-site requirement |
|---|---|
| All J | 0 through 6 |
| J ≥ 6 | 0 through 13 |

The bound refers to the initial pair and these two rays. In
particular it leaves room for later processing, a different ray,
or a detector using a different local pattern. The
[stationary instruction](MAJORITY_STATIONARY.md) still works
at its scheduled observation times.

## Why the test fails

For J ≥ 6 there have already been ordinary oscillations before
the broken transition. At the emission tick either

* sites p+2 and p+3 both hold one, or
* sites p+3 and p+4 both hold zero.

This [calculation](../../../Rule30/GridRevisitMajorityHigherScanStripe.lean)
needs only the preceding 01, 00 and possibly 01 pairs. It does
not assume anything about the transition that breaks. The
[board theorem](../../../Rule30/GridRevisitMajorityHigherScanStripeBoard.lean)
identifies those pairs in the actual weighted orbit.

To see why waiting a few steps fails as well, four consecutive
alternating outputs determine the input bit immediately to their
west. The input agrees with the stripe at its own absolute position.
Iterating that [local inverse](../../../Rule30/GridRevisitMajorityHigherScanStripeDelay.lean),
an alternating interval from i+d through i+4d after d ticks forces
the initial bit at i. Thus any interval covering p+2+d through
p+4+4d would force the adjacent equal pair to be alternating.
For d ≤ 13 a strip of length 45 beginning after either ray covers
this interval.

For the [remaining short cases](../../../Rule30/GridRevisitMajorityHigherScanStripeEarly.lean)
there is a separate obstruction. If the clock starts at site P at
relative time zero, sites P−3 and P−2 are both low two ticks before
that time. The same inverse reaches this fixed pair from any proposed
strip for J < 6 and d ≤ 6.

## Reproduction

On one common seven-input weighted board, with a separate low marker,
each assignment uses one ordinary orbit. The output gives the preceding
tick of the break relative to arrival, the absolute release tick and
site p, the five sites starting at p, and the final delay checked.

```sh
python -m research.general.grid_revisit.grid_revisit_majority_scan_stripe --backend avx512
python -m research.general.grid_revisit.grid_revisit_majority_scan_stripe --backend avx2
```
