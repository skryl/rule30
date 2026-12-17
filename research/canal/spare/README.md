# A spare cell protects a signal in flight

[Proof](../../../Rule30/CanalSpareResult.lean) · [Wire](../../../Rule30/CanalSpareLoss.lean) · [Replay](canal_spare.py)

One generated head starts a westbound signal. **From the first step
onward, either of its two leading highs can be erased once without
changing the first report time.** This holds at every intermediate
tick of a flight of any length F ≥ 2. Erasing the only high at
departure instead suppresses the report forever. These erasures test
causality on separate copies. The two original cells, including the
spare, arise autonomously under Rule 30.

## Moving source

Take any marked cyclic tag target and input. Use
[Drain and Chime](../../copper/chime/README.md) to keep the compiled queue
productive forever. Pick block j in advance. Let T be the elapsed
physical time at command K = 12j + 8.

At T the rank K+1 tap is high exactly when that command starts a
generated `0110`. Its physical polarity is inverted relative to the
first logical symbol. Flipping the tap excludes every parse with
the previous logical head, even at other command addresses.

[Setup](../../../Rule30/CanalSparePhase.lean) keeps one cell low immediately
east of the tap. Start with rank K forced low and extend the ray
once on a blank western interval. This leaves the new tap and its
eastern neighbor both low, including when the ranks are adjacent.
Advance this reference by the difference between the calibrated
age and the age of an empty tape at K, in physical ticks. For
strobe length P and tape u the difference is

```
P × 2^(K+1) × body(u).
```

Each unit of body toggles the new tap and restores everything east
of it. Its parity is odd precisely on a nonempty tape beginning in
zero. The installed row has a fixed phase-5 Canal background to the
west and a blank eastern background. The [program and every live
step](../../../Rule30/CanalSpareRead.lean) use this same Rule 30 orbit.

## Flight

Let L = T + F + 1, d = 41L. Follow the two sites starting at
d + 30 + F and one to its east, moving one cell west per tick.
While they cross the blank corridor, their values update by

```
(a,b) ↦ (a, a OR b).
```

The genuine high starts as `10`, then becomes `11`. One tick before
contact a high on the left inverts their disjunction into the input
of the [active-low panel](../../coupler/overview/README.md). That high also shields the
panel itself. The rest of the east is free.

| Pair immediately after a single replacement | First 01 at sites 0,1 |
| --- | --- |
| 00 | Never |
| 01, 10 or 11 | T + F + 72 + 129L |

[Response](../../../Rule30/CanalSpareLoss.lean) proves this table for both
original data values and every flight tick from 0 to F−1.
On ordinary positive runs, column zero first breaks its period-13
rhythm one tick after the first 01. Every negative run keeps that
rhythm and never shows 01.

## What is still scheduled

`DrainWire.cofinite` proves that all sufficiently late block indices
work on a marked input. Every index stays silent on a negative input.
**Those indices specify different installations.** Preparing the
launch uses the exact age through j, which can already reveal the
answer. The spare protects a transmission after a real launch.
It does not supply a receiver for an unknown launch time, recover
from losing both cells, or prove universality.

## Checks

```sh
lake build Rule30.CanalSpareResult
python3 -m unittest discover -s tests -p 'test_canal_spare.py'
python3 -m research canal_spare
```

The independent replay begins at departure with T = 0. It constructs
the full approach by inversion and checks the detector every tick
through 14 ticks after the predicted report. The four flight lengths
2, 7, 19 and 33 cover 992 short runs with both data values, two
eastern continuations, ordinary histories and every pair replacement
at every flight tick. Unbounded travel, earlier ticks including
setup, and infinite silence rely on the Lean proofs.
