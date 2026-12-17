# Why a quiet Lookout needs longer and longer return periods

[Column bound](../../../Rule30/TrackFrontPeriodColumns.lean) ·
[Width bound](../../../Rule30/TrackFrontPeriodWidth.lean) ·
[Westward reconstruction](../../../Rule30/TrackFrontPeriodBack.lean) ·
[Record count](../../../Rule30/TrackFrontPeriod.lean)

The [four gate cells keep coming back](../front_restart/README.md) during a
long wait. A clock with one fixed period cannot restore arbitrarily much
of the surrounding region at once.

Suppose a Rule 30 row first differs from the western Flare background at
site `a`. Let the entire region strictly west of `a+n` return to its
initial state after `p > 0` ordinary ticks. Even allowing an arbitrary
new eastern input at each tick, the following bound holds.

```text
n + 142 ≤ R(p)
R(0) = S(0) = 1
R(p+1) = 2R(p) + S(p)
S(p+1) = R(p) + S(p)
```

The bound grows exponentially. It gives a necessary condition at every
width and need not be sharp. The [198-cell example](../../coupler/compact/README.md)
passes it with room to spare.

## Three consequences

* **Returning strips.** A quiet chart of width `n` and period `m` visits
  needs `n + 142 ≤ R(11m)`. If an infinite quiet run exists, the
  [finite chart criterion](../../../Rule30/CouplerCompactResult.lean) supplies
  charts with arbitrarily large minimum return times.
* **Two columns.** Suppose the gate at `a` stays quiet forever and, after
  any transient, neighboring cells `i` and `i+1` repeat with a common
  period `p`. Then `i − a + 144 ≤ R(p)`. The transient can depend on
  the sites. One pair determines the entire western half by inversion of
  the ordinary local rule.
* **Choosing the eastern background.** The condition concerns temporal
  periods on the evolving row. A spatially periodic eastern background
  at initialization can still produce changing traces. The existence of
  a permanently quiet ready gate remains open, even with an arbitrary
  eastern half.

## Why three symbols suffice

At each tick record the two adjacent cells as 0 for `1*`, 1 for `01`
and 2 for `00`. This gives both the center and its OR with the neighbor.
Together with the next center, these recover the western cell by XOR.
The return supplies the wraparound value on the last tick. Applying the
same inverse rule repeatedly recovers all cells farther west.

Symbol 1 cannot be followed by 2. A high eastern cell with a low western
neighbor stays high on the next step. The recurrence counts words avoiding
that transition. The second count restricts the first symbol to 0 or 1.
Lean proves an injective numbering of the legal words below `R(p)`.

Equal records at two positions would make the initial western region agree
with a nontrivial translate. The shift must be divisible by 143, the
fundamental period of Flare. If the later position reaches the first
disagreement, the shift would copy a Flare cell into the discrepancy.
If both positions precede it, choosing only the last 143 background sites
makes the shift too small. Thus all records starting from `a−143` through
`a+n−2` must be distinct.

```sh
lake build Rule30.TrackFrontPeriodColumns
python3 -m unittest discover -s tests -p test_track_front_period.py
```
