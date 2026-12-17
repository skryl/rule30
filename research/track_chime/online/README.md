# One pass over the westbound flights

The [binary flight experiment](../flights/README.md) produces one
break depth per launch. We can now process that stream once, from launch
zero, without first surveying the input, calibrating depth levels or
replaying an earlier flight. The only setup is the cyclic rule table.

Lean proves that the reader reports once if the input halts and never
otherwise, for **every** cyclic tag system. Specializing to the
[fixed five-rule interpreter](../../penta/overview/README.md) gives the same equivalence for
any encoded two-counter machine.

**The reader is external.** The experiment still follows each flight to
its first failure. The comparison markers and timing pulses below require
unbounded positions. Raw flights can complete out of launch order. The
one-pass result is for the depth stream in launch order. An autonomous
binary alarm at a fixed site remains open.

## Read a command

Start at launch zero with no marker. Take three samples. Initially these
are three consecutive launches. Once there is a marker, count every
fourth subsequent flight reaching at least its depth to go from the
first to the second sample, then again to go from the second to the third.

Call the first and third depths s and r.

| Observation | Current head | Next marker |
| --- | --- | --- |
| s = r | empty, report now | stop |
| s < r | 0 | s |
| s > r | 1 | r |

For a zero the third sample is already the first sample of the next
command. For a one with an empty appendant, wait for the first subsequent
flight reaching depth s. It passes s and becomes the next command.
For a one with a nonempty appendant, select a later copy of the first
flight as described below and take the first flight reaching s after
that copy. Advance the cyclic rule index once per actual command.

### Why three samples suffice

In the proof let Q = 8ⁱ at command i, and let A be the launch number
plus the age of the initial patch. If the current word is u then
A = Q × (1 + D(u)), where D reads the head as the least significant
octal digit, using 3 for one and 5 for zero. Break depth increases
strictly with the exponent of two dividing A.

The marker makes the sample ages A, A+Q, A+2Q. Divide these by Q.
On empty, the first and third are 1 and 3, both odd. On a zero,
the first is 6 modulo 8 and the third is divisible by 8. On a one,
the first is 4 modulo 8 and the third is 6 modulo 8. For either live
case, the shorter depth has exponent 3i+1. Flights reaching that
depth recur every 2Q launches. Every fourth such hit gives the next
sampling interval 8Q. The reader never computes these exponents.

## Select a write while the stream advances

Let K be the octal value of the current appendant. For a nonempty
appendant K is at least three. From the first sample run a tentative
cursor that moves one unit every K launches. Discard it if the head
turns out to be zero or empty.

On a one, continue a provisional walk starting with the current triple.
In this walk always take the next command as if there were no append.
Update a separate marker as above, leaving the actual program phase
unchanged. On each triple start a half-speed pulse at the first sample
and a full-speed pursuer at the second. They first meet at the third
sample. Keep their meeting distance only when the walk reaches empty.

When the tentative cursor reaches that distance, select the current
launch. Its flight breaks exactly at s. After this launch take the
first flight reaching s to resume the actual program.

In the proof put U = Q × 8 raised to the length of u. The walk ends
with samples at ages U, 2U and 3U. The meeting distance is U.
The cursor reaches it at A+K×U, strictly after 3U. Thus the target
is learned in time, even for the smallest nonempty appendant. No
stored launch history is needed.

## Replay

```sh
python -m research track_chime_online
python -m unittest discover -s tests -p test_track_chime_online.py
```

The [one-pass observer](track_chime_online.py) consumes an iterator
from the [native runner](../../../native/track_chime_flights.cpp), with automatic
AVX2 or AVX-512 dispatch where available. On rule 0 and tape 1 it
sees the following events.

| First launch | Third launch | Head | Selected launch | Next command |
| ---: | ---: | --- | ---: | ---: |
| 0 | 2 | 1 | 40 | 44 |
| 44 | 60 | 0 | 44 | 60 |
| 60 | 188 | empty | — | — |

In particular the first empty command begins at 60 and the reader
reports **at launch 188**. The report requires the third sample.
On rule 1 with exactly the same raw initial row, the program keeps
replacing its one forever. There is no empty report.

The [tests](../../../tests/python/track_chime/test_track_chime_online.py) also cover all 15
binary tapes of length through three and 25 two-rule tables, at a
finite replay budget. Iterators that fail on reads beyond a decision
check that each report or transition can stop at its final sample.

## Lean checks

* [Front](../../../Rule30/TrackChimeFrostFlightOnlineFront.lean) and
  [Decode](../../../Rule30/TrackChimeFrostFlightOnlineDecode.lean) prove
  sample spacing, the three-way comparison and the new marker.
* [Shadow](../../../Rule30/TrackChimeFrostFlightOnlineShadow.lean) and
  [Timer](../../../Rule30/TrackChimeFrostFlightOnlineTimer.lean) prove the
  provisional walk, pulse contact and selected launch.
* [Run](../../../Rule30/TrackChimeFrostFlightOnlineRun.lean) proves the
  interpreter invariant and forward progress.
* [History](../../../Rule30/TrackChimeFrostFlightOnlineHistory.lean) proves
  that identical break streams through the report launch give the
  same report.
* [Result](../../../Rule30/TrackChimeFrostFlightOnlineResult.lean) proves
  uniqueness and the halting equivalence. Every flight through
  launch c has physically broken by tick 2c + 1 + D(initial tape).
