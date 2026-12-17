# Following a program by reading two cells per command

The [adjacent raw pair](../twins/README.md) can choose the next
appointment itself through a small external controller. The controller
does not receive an ordered flight stream, occupancy marks or a trace
of commands. When the initial tape length is supplied, its only reads
of the evolving row are **two adjacent bits per command**.

Without the length there is one optional extra operation. On the
first actual append, a temporary walk reads the remaining input using
the same two-cell rule. It also reads an empty pair. It never runs again.

**The controller is external.** It keeps unbounded integer clocks,
computes moving addresses from a reference singleton, and routes
control according to the raw bits. The reference calibration is
independent of both the program and the input. The selected eastern
bit is exactly the empty signal. Unselected highs can occur on either
outcome. No stationary detector or autonomous scheduler is claimed.

## The update

Begin at command i = 0, launch n = 0 and interval F = 1. With an
initial length h, set U = 8ʰ. Otherwise leave U unknown. At station i
use the immediate pair when U is unknown, the second copy otherwise.

| Pair, west first | Action | Next launch |
| --- | --- | --- |
| 01 or 11 | Stop | — |
| 10 | Read a zero | n + 2F |
| 00 | Read a one | n + 4F + K×U |

K is the fixed octal encoding of the current appendant, using 3 for
one and 5 for zero with the first digit least significant. If K is
zero its contribution is zero even when U is unknown. Only on a one
does the current rule append. After a nonempty append multiply U by
eight for each appended bit. Then advance the cyclic phase and
multiply F by eight. There is no tape register in this controller.

The [calibration](../stencil/README.md) and
[one-tick adjustment](../twins/README.md) give the ray depth d and
delay L for command i alone. Read the immediate pair at tick n+L,
sites n+L+15−d and n+L+16−d. The second copy lies 4F ticks and 4F
sites farther east.

## Learning the spacing once

If K is positive and U is unknown, start the temporary walk at
command i+1 and launch n+4F. Read the immediate pair. Move on by
two intervals for zero or four for one, ignoring all appends.
Multiply the interval by eight at each step. At the first empty pair
save this interval as U. Use it to finish the pending real write.

All reads occur in strictly increasing time. On the provisional
empty pair the launch plus the age of the initial patch equals U.
The extra physical delay is strictly below 2U. Thus this last query
finishes before 3U. Every nonempty K is at least three, so the real
next command is still ahead.

Once U is known the two sites of the next appointment both lie in
the ordinary future light cones of both preceding sites. This covers
the entire run when starting with the length. The provisional walk
has a chronological bound only. It may finish too far west to route
its answer back at unit speed.

## Worked run

With rule 0 and input 1, the controller without a length makes the
following four requests.

| Operation | Tick | Sites | Pair |
| --- | ---: | --- | --- |
| Command 0 | 0 | 12–13 | 00 |
| Temporary end of input | 4 | 12–13 | 11 |
| Command 1 | 76 | 84–85 | 10 |
| Command 2 | 316 | 315–316 | 01 |

The temporary read yields U = 8. The pending rule has K = 5. The
next launch is therefore 4 + 5×8 = 44. Its second copy at tick 76
reads the generated zero. The final high at site 316 is the selected
report. The 11 at tick 4 is a survey result and never reports a halt.

With length one the first read is the pair 00 at tick 4, sites 16–17.
There is no temporary read. The other two commands are identical.

## Verification

```sh
make orbit_fast
python -m research track_chime_point
python -m research track_chime_point --sized
python -m unittest discover -s tests -p test_track_chime_point.py
lake build Rule30.TrackChimeFrostFlightPointTrace
```

The [replay](track_chime_point.py) passes the controller a function
that returns just two bits. The simulator advances its closed
128-ray window from one request to the next using the native runner.
A separate source check runs after the observer has finished.
The [tests](../../../tests/python/track_chime/test_track_chime_point.py) include scalar/accelerated
agreement, a longer suffix survey, one hundred consecutive writes on
a synthetic input port and sensitivity to each initial bit.

* [Look](../../../Rule30/TrackChimeFrostFlightPointLook.lean),
  [Survey](../../../Rule30/TrackChimeFrostFlightPointSurvey.lean) and
  [Memo](../../../Rule30/TrackChimeFrostFlightPointMemo.lean) verify raw
  input, updates and the single optional survey.
* [State](../../../Rule30/TrackChimeFrostFlightPointState.lean) and
  [Time](../../../Rule30/TrackChimeFrostFlightPointTime.lean) prove deterministic
  progression, chronology, unit-speed cone bounds once loaded and
  exact equality of repeated pairs, including empty.
* [Result](../../../Rule30/TrackChimeFrostFlightPointResult.lean) proves
  uniqueness and equivalence to halting for every cyclic table and
  both modes on the [fixed five-rule interpreter](../../penta/overview/README.md).
* [Trace](../../../Rule30/TrackChimeFrostFlightPointTrace.lean) proves that
  another row agreeing on just the queried pairs through a report can
  reproduce that report. Supplying the length excludes every survey
  query.
