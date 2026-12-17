# The four bits that return on a quiet Lookout run

[Result](../../../Rule30/TrackFrontRestartResult.lean) ·
[Window](../../../Rule30/TrackFrontRestartStep.lean) ·
[Kernel check](../../../Rule30/TrackFrontRestartCheck.lean) ·
[Generator](track_front_restart.py)

Start in a [ready Lookout state](../../coupler/wicket/README.md). At every
eleven-tick visit a low on its fourth cell releases the alarm.
**Every stretch of 32 quiet visits contains the same physical word
0101** at the gate, read in increasing site order. On any run that
stays quiet forever, the gap between successive visits to this
word is at most 352 ordinary ticks.

This is a return of the four gate cells with their western half.
The eastern region is allowed to change throughout. In particular
this neither requires nor establishes a periodic whole row. The
[three outcomes](../front_cases/README.md) leave this latch as the only
unbounded wait for that Flare alarm. We still need to know whether
infinite silence is possible and how to drive a later release from
a genuine computation.

## Why the wait between returns is bounded

At a quiet ready visit the prefix is one of the following.

* **0101** reaches the desired return immediately.
* **0111101** reaches 0101 at the next visit. The
  [seven-cell invariant](../../../Rule30/TrackFrontRestartHigh.lean) allows
  either eastern input at each of the eleven intervening ticks.
* **011111** has a positive rank at most 30. If another such visit
  follows immediately, [the rank strictly decreases](../../../Rule30/TrackFrontRestartStep.lean).
  Hence at most 30 of these visits can occur in succession.

After up to 30 visits of the third kind the second kind can
consume one more visit. The next quiet visit has to be 0101.

## The finite certificate

The generator starts with six cells. It follows all possible
eleven-step returns, branching over both values of the next eastern
cell at each ordinary tick. It extends prefixes only on directed
cycles. This terminates at width 38. The resulting binary tree has
201 leaves. Their widths vary. A shorter prefix retains the maximum
rank of its two children, so an unknown suffix cannot hide an
increase. Lean checks every possible return and proves the bound
on actual unmodified Rule 30 orbits. The bound need not be sharp.

The independent tests use literal triples and replay an autonomous
191-miss example on every visit through the first low. This finite
example illustrates the theorem without asserting an infinite wait.

```sh
lake build Rule30.TrackFrontRestartResult
python3 -m research track_front_restart
python3 -m unittest discover -s tests -p test_track_front_restart.py
```
