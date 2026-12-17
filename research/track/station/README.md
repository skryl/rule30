# Learning where to read a generated bit

[Station](../../../Rule30/TrackStationResult.lean) finds the next head on the
first return of a [Ray](../ray/README.md) sweep. For every bit that was
appended during execution, the station that reads it was absent at
installation. A real interruption of an earlier sweep taught the
observer where to look. The discovery finishes before the command
starts, including its physical travel time.

Each station here is a few bits of **external** state at a moving
depth. The observations are real Rule 30 cells. The station flags,
ordering buffer, control and [Pointer](../pointer/README.md) particle
timer have no known implementation in those cells. There is no
autonomous Rule 30 detector in this result.

## What a station does

Number depths west from the moving eastern tip. At each logical tick
the observer receives one ordered sweep, consisting of highs through
the first low, inclusive. The low terminates the sweep. Each depth has
a latch that becomes occupied on its first termination and stays
occupied. That first termination emits a pulse. The
[local latch law](../../../Rule30/TrackStationSetup.lean) and
[record equivalence](../../../Rule30/TrackStationLearn.lean) show that these
pulses replace Needle's running minimum.

Initialize the stations for an n-bit tape by marking the depths of
the first 3n reference ranks. These depend on n alone. Place the
front marker at depth one. Begin looking after the initial sweep.

1. On the next arrival at the marker, clear it. Continue on the same
   sweep to the next already occupied station. Its bit is the head.
2. If high, follow that sweep to its first low. If low, wait at the
   occupied station for the very next sweep to reach it, and follow
   that sweep to its first low. Put the front marker at the selected
   termination.
3. For a low or an empty rule, finish immediately. Stop exactly when
   the selected termination emits a fresh pulse. For a high with
   nonempty rule, launch the slow timer particle on this same sweep.
   Feed the first two fresh pulses from then on, counting the current
   pulse if present. Finish on the final return.
4. Advance the cyclic rule and repeat after the completion tick.
   Latches continue to update on every sweep while waiting.

The observer needs no saved first-hit position or running minimum.
The marker can be a single bit at one depth. The proof uses its
position to describe the state. Comparing positions of separate
sweeps is unnecessary. The number of stations and the timer's range
can grow without bound.

## Why the station is ready

Let D(i) be the first discrepancy depth at reference age 2^i.
These depths increase strictly with i. At logical tick t a depth is
already occupied exactly when it is D(i) for some i with
2^i < initial age + t. This statement includes the initial marks.

At raw command k write j = 3k and F = 2^j. The front marker is D(j).
The next occupied site is D(j+1). Its reference age is 2F. At the
first sweep reaching the marker, the sample there is high exactly
when the source head is high. If low, the next arrival here is 2F
ticks later. This makes the new marker D(j+3) in either case.
[Selection](../../../Rule30/TrackStationHit.lean) proves the exact deletion
date. [Completion](../../../Rule30/TrackStationStep.lean) lands exactly at the
next launch, including after a write.

For k ≥ n, D(j+1) was initially unmarked. Its discovery starts at
absolute age 2F. Its travel costs at most 2F more ticks. Every live
command starts at age at least 5F. Thus a generated head always uses
a station whose discovery has already finished. The
[bound](../../../Rule30/TrackStationAhead.lean) depends on no future halt time.

## Scope and replay

For every cyclic program on a nonempty initial tape, the observer
reports iff the source halts. On every encoded two-counter program
and initial configuration, under the fixed eight-rule Twin table, a
halting source gives exactly one logical report and a nonhalting one
never reports. The [causality theorem](../../../Rule30/TrackStationResult.lean)
requires only the initial latches and the first interruptions through
the logical report tick. Ordered delivery can delay real observation.

```sh
make orbit_fast
python -m research track_station
python -m unittest discover -s tests -p 'test_track_station.py'
lake build Rule30.TrackStationResult
```

For cyclic rules `0` and `10`, scalar and accelerated replays agree
through 33,000 logical ticks. Both first generated heads use depth
17. Neither input premarks it.

| Tape | Discovering sweep | Physical discovery | First generated read, logical | Report |
| --- | --- | --- | --- | --- |
| 01 | 75 | 83 | High at 2507 | Logical 32715, ready 32735 |
| 11 | 73 | 81 | Low at 19785 | None through 33000 |

The first generated reads are 128 logical ticks earlier than the
third-hit comparison. The harness independently checks the source
head, exact completion ages and earlier discovery of every generated
station it uses.
