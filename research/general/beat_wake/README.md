# When the period-80 receiver stays quiet

The [Beat detector](../../coupler/beat/README.md) at site a−1 listens for two
successive zeros. The initial row must match the clock through site
a+2. With **any eventually periodic eastern tail**, a report occurs
if and only if some initial cell differs from the pure clock.
Every nontrivial finite patch triggers it, however far east. This
[theorem](../../../Rule30/BeatWakeResult.lean) rules out using this receiver
and initialization for general halting with distinct live configurations.
Other clocks and other initializations remain open.

There is a stronger [pair result](../../../Rule30/BeatWakeAlarm.lean). The east
can be completely arbitrary, even aperiodic. If two distinct initial
rows agree at every site strictly east of b, at least one must report by

```text
120(b − a) + 1152 ticks.
```

Hence there is at most one silent row for a shared eastern tail.
Changing any nonempty finite set of cells east of a+2 on a silent
row wakes this detector. For a single finite perturbation of the pure
clock, take b to be the last change. If instead a different background
of period p begins at site c, take b = c−1+80p.
The bound is a proved consequence of the model. The detector itself
only compares the current and previous bits, with no timed sampling.

## Why the periodic case is rigid

Suppose the detector stays silent but the initial state differs from
the pure clock. The first differing position d(t) must exist at every
tick t and satisfy both inequalities for a single constant u.

```text
2t + 3a − 22 ≤ 3d(t)
d(t) ≤ t + u
```

The [lower bound](../beat_reach/README.md) follows from the silent region
expanding by ten sites every fifteen ticks. The [upper bound](../../../Rule30/BeatWakeEast.lean)
compares the row with its translate by 80 times the eastern period.
Equality would force the pure clock everywhere by repeated translation
to the west. Otherwise the rows agree far enough east and have a
rightmost difference. Rule 30 transports that difference exactly one
site east per tick. The two positions cannot both match the clock
because the translation preserves its phase.

[Wake.corridor](../../../Rule30/BeatWakePath.lean) proves these bounds for
infinite time. The [speed certificate](../../coupler/beat_gap/README.md) excludes
this possibility. Either the discrepancy eventually advances at most
3/5 sites per tick, up to a bounded error, or it always advances at
least 6/5 sites per tick, again up to a bounded error.

## Why a shared tail suffices

Use the [unique predecessor](../../../Rule30/BeatWakeFollow.lean) of the
clock to follow a nontrivial discrepancy for as long as needed.
At tick t = 5(b−a)+27, the two rows still differ somewhere through
site t+b by rightmost propagation. At least one row therefore has
d(t) ≤ t+b. Its first discrepancy began at d(0) ≥ a+3,
which rules out remaining in the fast class at t.

For m = 3(b−a)+28, the slow bound now puts d(15m) at or west of
a+10m+1. The [receiver response](../../coupler/beat_wire/README.md) guarantees
a first report by 40m+32. [Wake.moment](../../../Rule30/BeatWakeBound.lean)
checks this arithmetic and the physical implication.

[Independent replay](beat_wake.py) uses anchor 1. For all 32
five-site choices followed by the pure clock, only `11011` stays
quiet within the bound, and the latest report occurs at tick 56.
All 32 choices with either of two different periodic tails report
by tick 48. These are finite checks of the general Lean results.

```sh
lake build Rule30.BeatWakeAlarm
make orbit_fast
python3 -m unittest discover -s tests -p test_beat_wake.py
```
