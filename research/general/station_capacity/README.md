# How much data can two clock traces hide?

In Rule 30, two separated sites with data-independent readings limit
the number of distinguishable tapes **everywhere from the eastern
site to the far west**. There is no assumption on the backgrounds or
the shape of the clocks. They may even be different, irregular traces.

Put w unobserved cells between the sites. In the first w ticks,
including tick zero, let L count the lows of the eastern site. Suppose
both observed sites keep exactly the same respective traces across a
family of runs, forever. The family has at most **2ᴸ distinct
histories** at and to the west of the eastern site.

For example, if w = 4 and the eastern trace begins 1011, at most one
bit can be retained anywhere in this region. Making the western tape
longer cannot increase that number. Even a reader allowed to examine
arbitrary locations and dates in that region faces this bound.

## Finite observation

Suppose the two traces agree across runs only from tick 0 through
tick H, with H ≥ w. The same bound applies between the sites for
that whole interval. At tick t it also includes every cell up to
H−t places west of the western site. Distinct histories may be
witnessed at different sites and ticks for different pairs of runs.

[StationCapacity.bits](../../../Rule30/StationCapacity.lean) bounds the
number of independent binary choices. The proof records only L
auxiliary bits, taken immediately east of the eastern site when
that site is low. At every other tick, the OR in Rule 30 is
already known to be one. The identity

```
west(t) = center(t+1) XOR (center(t) OR east(t))
```

then recovers the w hidden initial cells, one more for each tick.
The two observed traces drive their subsequent evolution. Applying
the same identity at the western site recovers the triangle beyond it.
Two different histories in that region must have different records.

## A stronger result for Canal

[Two Canal clocks 41 cells apart](../../watch_head_canal/between/README.md)
have a stronger property. They need only follow the period-13 trace
with the western site one tick ahead. Let d be the eastern site.

* If they stay on time through H ≥ 77, then at any time t between
  24 and H the entire row from **d−41−(H−t) through d** is the
  ordinary background.
* If they keep ticking forever, the entire western half-line is
  ordinary from tick 24 onward. No other site needs to be watched.
* A different value at d−i on tick t ≥ 24 forces at least one of
  the two columns to deviate by tick max(77, t + max(0, i−41)).

[Clocks.triangle and settledWest](../../../Rule30/WatchHeadCanalBetweenWest.lean)
derive this by continuing the inverse calculation west of the
original link. For example, with H = 204 and t = 24, only two
observed columns force all 222 cells from d−221 through d.

This rules out a passive bank of independently writable cells
hidden behind the same two enduring clocks. Storage east of the
eastern clock, data-dependent clock histories and moving stations
remain possible. A halt signal can deliberately interrupt a clock.

```sh
lake build Rule30.StationCapacity Rule30.WatchHeadCanalBetweenWest
```
