# When can the period-80 receiver stay silent?

The [Beat detector](COUPLER_BEAT.md) at site a−1 listens for two
successive zeros. Suppose the clock initially fills the west through
site a+2, the east is eventually periodic with **any** positive period,
and at least one cell differs from the pure clock. If the detector
stays silent, the first differing position d(t) must exist at every
tick t and satisfy both inequalities for a single constant u.

```text
2t + 3a − 22 ≤ 3d(t)
d(t) ≤ t + u
```

The [lower bound](BEAT_REACH.md) follows from the silent region
expanding by ten sites every fifteen ticks. The [upper bound](Rule30/BeatWakeEast.lean)
compares the row with its translate by 80 times the eastern period.
Equality would force the pure clock everywhere by repeated translation
to the west. Otherwise the rows agree far enough east and have a
rightmost difference. Rule 30 transports that difference exactly one
site east per tick. The two positions cannot both match the clock
because the translation preserves its phase.

[Wake.corridor](Rule30/BeatWakePath.lean) proves these bounds for
infinite time. [Wake.Gap](Rule30/BeatWake.lean) says no trajectory of
first differences can satisfy both slopes, even with arbitrary additive
constants. `Wake.reduction` explicitly takes this last statement as a
hypothesis. If established, only the pure clock can be silent with
these exteriors. That would disqualify this receiver for distinguishing
a general live program from a halting one when both seeds change the
pure clock. The argument only concerns this clock and initialization.

```sh
lake build Rule30.BeatWakePath
```
