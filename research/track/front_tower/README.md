# What a forever-quiet Wicket would have to do

[Classification](../../../Rule30/TrackFrontTowerResult.lean) ·
[Period growth](../../../Rule30/TrackFrontTowerDivide.lean) ·
[Removing startup delays](../../../Rule30/TrackFrontTowerLock.lean)

A site *settles* if its trace eventually repeats with any positive
period. Different sites can have different periods and startup delays.
Assume a [ready Wicket](../../coupler/wicket/README.md) at site a stays quiet forever.
[Lean proves](../../../Rule30/TrackFrontTowerResult.lean) that one of two cases
must occur.

* **An aperiodic eastern region.** There is a first site b ≥ a that
  never settles. Every site to its east also fails to settle. All
  sites to its west settle.
* **Growing periods.** Every site settles. Through any site i the
  entire western half-row has a least eventual period p(i) in ordinary
  ticks. Going east, each period divides every later period. Strict
  increases occur arbitrarily far east, each at least a doubling.

These are necessary conditions. Existence of a forever-quiet
continuation is open. The first case concerns time traces on an
evolving row. The eastern half at initialization could still be
spatially periodic.

## Why there are no holes

The western Flare background supplies a period-eleven clock throughout
the wait. Any other settling cell and that clock enclose a finite
strip with eventually periodic boundaries. The [strip argument](../heartbeat/README.md)
gives a common period for the entire half-row through the new cell.
Thus the set of settling sites is closed to the west.

## What changes at a period increase

If both p and q are eventual periods through a site, the remainder
of q modulo p also works after the later startup. A nonzero remainder
contradicts minimality of p. Applying this to an eastern extension
gives divisibility. The [record count](../front_period/README.md) gives

```text
i − a + 143 ≤ R(p(i)).
```

This forces further increases beyond every fixed cut. Whenever
p(i+1) exceeds p(i), the new site by itself must violate the old
period at arbitrarily late times.

## Starting every clock in phase

In the second case there is another quiet row with the same western
background and the same gate location. Each half-row through i repeats
from tick zero with period p(i). To construct it, take the value of
each site at sufficiently late multiples of its period. Any two such
choices agree by using a common multiple. Every finite cone agrees
with a late shift of the original orbit because the easternmost site
of the cone has a common period with its western half.
[Origin](../../../Rule30/TrackFrontTowerOrigin.lean) and
[Lock](../../../Rule30/TrackFrontTowerLock.lean) prove this simultaneously for
all sites. The construction gives no computable or periodic eastern
tail in general.

For example, the [198-cell returning strip](../../coupler/compact/README.md) has
an initial period of 11 through a+1, then 22 from a+2 through the
verified strip. The next increase is unknown. That chart allows a
fresh exterior bit on each tick. It only verifies a finite prefix
of this proposed construction.

```sh
lake build Rule30.TrackFrontTowerResult
python3 -m unittest discover -s tests -p test_track_front_tower.py
```
