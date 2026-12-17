# Two counter arrivals cancel on equality

One input half carries X and a rightward discrepancy. The other
carries Y and a leftward pulse. **Either arrival alone fires the
stationary detector. Simultaneous arrivals silence it forever.**
The detector checks for 0011 at sites −2 through 1 on every tick.

This gives a fixed 21-label ordinary counter program halting
exactly when X and Y differ. On equality the same Rule 30 orbit
supports an increment of X and the unbounded alternating transfers
of [joint growth](../counter_joint/README.md). There is also
a recurring raw signal from the collision, and a separate one-bit
launch variant for a later alarm.

## Replays

```sh
lake build Rule30.CompassGrowthCounterRaceCancelWake
python3 -m research compass_growth_counter_race_cancel 1 2
python3 -m research compass_growth_counter_race_cancel 2 1
python3 -m research compass_growth_counter_race_cancel 1 1 --legs 2
python3 -m research compass_growth_counter_race_cancel 1 1 --receiver 0
python3 -m research compass_growth_counter_race_cancel 1 1 --release 2
python3 -m research compass_growth_counter_race_cancel 1 1 --wake 42
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_cancel.py'
```

| X | Y | Change to the experiment | First detector hit |
|---|---|---|---|
| 1 | 2 | None | 609 |
| 2 | 1 | None | 598 |
| 1 | 1 | None | Never |
| 1 | 1 | Remove site 6 at the tie, using `--remove-x` | 598 |
| 1 | 2 | Set site 13 high at X zero, using `--add-y` | Never |
| 1 | 1 | Reverse site 8 on the third marker visit, using `--release 2` | 620 |
| 1 | 1 | Reverse one negative site **at initialization**, using `--wake 42` | 1075 |

Every replay checks the intervening detector ticks. The absence of
any future hit on a quiet branch is proved in Lean. The first
three rows use the unmodified ordinary machine. All later rows
are separate experiments.

## A fixed two-input receiver

Write C(i) = 286(i + 1) + 3, with i starting at zero. As long as
both tests are reached, the raw Y triple at sites 12–14 at tick
C(i) − 1 is 001 on zero and 000 on positive. It writes the zero bit
at 13. The raw X triple at sites 6–8 at tick C(i) is 100 on zero
and 000 on positive. It copies its first bit to site 7. The two
input bits coexist at tick C(i).

| X zero at 6 | Y zero at 13 | Sites 6–13 | First result |
|---|---|---|---|
| 0 | 0 | 00001000 | No hit through +34, compare again |
| 0 | 1 | 00001001 | Hit at +23 |
| 1 | 0 | 10001000 | Hit at +34 |
| 1 | 1 | 10001001 | Quiet forever, enter growth |

The time of the first hit identifies which counter emptied first.
A pair of positive tests advances to the next comparison. On
exactly one zero the program halts. On two zeros the program
performs INC X, enters the slow one-unit transfer, then alternates
slow and fast transfers indefinitely. The table has one Y test,
two X tests indexed by the Y bit, one increment, one halt and
sixteen growth labels. The stationary detector needs no clock.

There are **two different guarantees** about using the receiver.

* At any earlier positive comparison the actual row on sites
  −36 through 35 agrees with the common periodic reference.
  Replace just 6 and 13 by any pair of bits. Through the next
  34 ticks a hit occurs exactly for unequal bits. The `--receiver`
  experiment extracts this 72-cell cone from a single orbit and
  tries all four pairs. It makes no claim about later arrivals
  from outside this finite interval.
* At the true X zero the entire half-line below site 6 agrees
  with the reference. In this case setting 13 high gives the
  persistent 11 response, with **no condition on any cell
  above 13**. This applies both to a natural tie and to adding
  a Y bit on an X-only arrival. Removing the X bit at that same
  contact restores the exact incoming Y orbit, including its
  own report time.

## Geometry and recurrence

The reference at contact is bit 129 + j of the period-143
[Flare pattern](../../../Rule30/CompassQueueFlareBase.lean). As in the
[split comparison](../counter_race/README.md), nonnegative
sites carry the usual wave for amount Y + 1, only a wall followed
by three ones and a blank exterior. Negative sites carry the
inverse of a single change at site 6 after C(X) ticks. This
inverse uses only X and the same wall. It has a fixed periodic
left exterior. The encoder never compares the inputs or runs
the source table. The patch size is linear in X + Y.

The rightmost lower discrepancy travels one site right per
tick. A short nine-row strip verifies darkness as it passes
the detector. At a tie the prefix 10001001 enters the stationary
invariant after five ticks. The closure check includes both
possible values of the next unknown cell at every transition.

At **C(X) + 7 + 11m** after a tie the first discrepancy from the
reference is a zero at site 8, followed by two zeros. Any one
of these visits can be used to launch a fresh wave by reversing
that cell alone. Its first hit is exactly sixteen ticks later.

There is also an unedited delayed experiment. For any d ≥ 0
let W = C(X) + 38 + 11d. Reverse the initial cell at −2 − W.
The new rightmost difference reaches site −2 at W, exactly when
the unperturbed stationary word would be 1011 on a tie. The
detector now sees 0011. Earlier marker visits through index d
are preserved. On unequal inputs the original first report
wins unchanged. The added initial site depends only on X and d.

The delayed input is independently scheduled. It does not
constitute a general feedback loop. The ordinary transfer still
uses three externally followed positions. Rearming this comparison
from arbitrary register outputs remains open.

## Lean references

All names below are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel`.

| Results | Scope |
|---|---|
| [accept, persist, quiet](../../../Rule30/CompassGrowthCounterRaceCancel.lean) | Eight controlled cells, permanent protection independent of the upper suffix |
| [pins.table, receiver](../../../Rule30/CompassGrowthCounterRaceCancelPort.lean) | Exact finite exclusive OR and arrival times |
| [under, ahead, untouched](../../../Rule30/CompassGrowthCounterRaceCancelLaunch.lean), [trace, safe](../../../Rule30/CompassGrowthCounterRaceCancelStrip.lean) | Physical separation and the complete pre-contact interval |
| [xGate, yGate, common, finite](../../../Rule30/CompassGrowthCounterRaceCancelRead.lean), [xWins, yWins, verdict, interfere, suppress](../../../Rule30/CompassGrowthCounterRaceCancelResult.lean) | Both ordinary tests, detector and single-site interventions |
| [afterTie](../../../Rule30/CompassGrowthCounterRaceCancelMarker.lean), [scan](../../../Rule30/CompassGrowthCounterRaceCancelScan.lean), [Visit.response, enter](../../../Rule30/CompassGrowthCounterRaceCancelObserver.lean) | Repeated release and real growth handoff |
| [chooseY, chooseX](../../../Rule30/CompassGrowthCounterRaceCancelMachine.lean), [simulation](../../../Rule30/CompassGrowthCounterRaceCancelSim.lean), [encoded, separate, correct, behavior](../../../Rule30/CompassGrowthCounterRaceCancelCode.lean) | The fixed binary encoding and stepwise ordinary machine |
| [fresh, still, scheduled](../../../Rule30/CompassGrowthCounterRaceCancelWake.lean) | Independent later launch on the initial row |
