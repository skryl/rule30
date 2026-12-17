# Four ways to suppress the Drain alarm permanently

The [Drain program](../../compass_queue/flare_resend_drain/README.md) alternates
appendants 10 and 0. Its input 010 empties at tick 57 on the Binary
Queue. Input 011 keeps writing forever. Here **one initial bit**
at site 1556 separates the two runs. Their western receiver, clock
period and remaining 1,553 patch cells are identical.

The active run first shows `0011` at sites −2…1 at tick 3,175.
The productive run never shows it. Each single edit below independently
silences the active run forever. The ordinary executions use no edits.

| Tick | Physical site | Moving rank | Value | Role |
|---|---|---|---|---|
| 3 | 1561 | 2 | 1 | Write the zero |
| 21 | 1576 | 4 | 0 | Wait behind the last input symbol |
| 33 | 1588 | 4 | 0 | Reread the generated zero |
| 57 | 1610 | 5 | 0 | Empty queue |

The [clock](../../../Rule30/MovingReelDrainClock.lean) verifies the three
literal input sites, the moving taps and every live transition.
[Edge](../../../Rule30/MovingReelDrainEdge.lean) compares two moving columns
on each orbit. Their exact agreement until tick 156 protects the
entire western prefix. The [same opening](../../../Rule30/MovingReelDrainGate.lean)
then sees a low on 010 and a high on 011 or any of the four
[diagnostic runs](../../../Rule30/MovingReelDrainVeto.lean).
[Result](../../../Rule30/MovingReelDrainResult.lean) proves the alarm and
permanent silence. The dependence on each tested cell does not
establish an exclusive causal path.

This is one prepared opening at tick 156. It covers a fixed pair
of tapes and a single generated zero. An unbounded succession of
unscheduled reads remains open.

```sh
lake build Rule30.MovingReelDrainResult
make orbit_fast
python3 -m research moving_reel_drain
python3 -m unittest discover -s tests -p 'test_moving_reel_drain.py'
```

[Replay](moving_reel_drain.py) uses a common lower patch computed
once, flips the literal input site for 011 and checks every alarm
start through tick 3,499 on all six runs.
