# Follow one moving cell to hear the queue

A single observer can start at column −1, wait for a missed beat,
then follow the eastward light ray of the changed cell. It can
read the front of a cyclic tag queue by sampling that ray three
times. **The first and third readings differ exactly on an empty
queue.** It starts the next command directly on that same ray.

This removes two tasks from the [earlier reader](../cone/README.md).
No one has to choose a pair of new columns or compare two waiting
times. The local steering can use a finite state machine. Every step
either stays at the same column or moves east by one cell.

**This is still an external reader.** An external clock schedules
when to listen and when to sample. Its arithmetic uses unbounded
registers. The Rule 30 orbit has real, measurable voltage changes,
but it has no known device that follows this path, schedules these
operations or announces the result at a fixed location. Universality
remains open.

## Listening and following

Use the [same initial row, header and retry dates A, B](../cone/README.md).
Write Q for the current unit of time. Initialize the sensor at −1
with phase 17, moving east every tick.

1. At A + 4Q, start listening **wherever the sensor currently is**.
   Copy the carried phase to a second phase register.
2. If the local cell agrees with the Flare bit of the second phase,
   stay put. Decrement the carried phase and add 39 to the second
   phase, both modulo 143.
3. On the first disagreement, move east on every tick. Preserve the
   carried phase. Stay in this mode until the next command.
4. Read the actual local bit at B, B + 2Q and B + 4Q. Use the
   result to schedule the next command with the ordinary queue timers.

There are at most 143 × 144 steering states, including the cruising
mode. The position, wait and index of the chosen ray are never
arguments to the steering decision.

| Queue | Raw voltage on the chosen ray | Three samples |
| --- | --- | --- |
| One | Flips after Q at every phase | Same, same, same |
| Zero | Flips after 2Q at every phase | Same, opposite, same |
| Empty | Flips after 4Q at every phase | First and third differ |

## Why a missed beat finds precisely this ray

A ray has coordinate j = x − t. Moving east at speed one keeps j
fixed. Waiting for one tick decreases j by one. At the opening,
the ray where the row first differs from its initial values as we
scan from the east is the one carrying the required voltage.
Specifically, the three cases have zero, one and two extra factors
of two in (A + 4Q) / Q. The rightmost change at that dyadic level
moves east at exactly one cell per tick.

On the next command Q grows eightfold. Its first changing ray
therefore lies strictly farther west in moving coordinates than
the previous one. It catches the listening sensor from behind.
The sensor never needs to move back or jump across space.

The same three-sample test works at every starting phase from
A + 9Q through B + 6Q inclusive. Even the last triple finishes
before the next listening command. The observer can postpone
B by arbitrarily many whole retry periods, postponing later
commands accordingly. If a source halts, every later command
reports empty. Any unbounded subsequence of successful visits
suffices to detect halting.

## Exact replay

```sh
python -m research track_chime_ray --count 3
python -m unittest discover -s tests -p 'test_track_chime_ray.py'
```

The [Python observer](track_chime_ray.py) uses the
[128-ray SIMD runner](../../../native/track_chime_cone.cpp) with no cell edits.
The native program follows the entire suffix at every ordinary tick
and uses ray coordinates only to access the simulated cells.

For input `1` and the sole appendant `0` the second visit reads
the zero written after the first visit.

| Visit | Start listening | Ticks stationary | Ray j | Samples | Result |
| --- | ---: | ---: | ---: | --- | --- |
| 0 | 165,675,008 | 38 | −39 | 000 | One |
| 1 | 1,308,622,848 | 9 | −48 | 101 | Zero |
| 2 | 10,200,547,328 | 11 | −59 | 110 | Empty |

Changing the appendant to `1` yields three consecutive ones.
Both sources give zero, empty, empty from `0`. These are small
fixtures. The proof also covers the much larger fixed interpreter.

## Lean proof map

* [Clock](../../../Rule30/TrackChimeRayClock.lean) proves the raw voltage
  identities at all phases.
* [Sweep](../../../Rule30/TrackChimeRaySweep.lean) and
  [Lock](../../../Rule30/TrackChimeRayLock.lean) prove local steering and
  acquisition.
* [Walk](../../../Rule30/TrackChimeRayWalk.lean) and
  [Orbit](../../../Rule30/TrackChimeRayOrbit.lean) prove the online readout,
  the speed bound, coverage of all times and exact handoff from
  each visit to the next.
* [Result](../../../Rule30/TrackChimeRayResult.lean) gives `Ray.retries`,
  `Ray.universal`, `Ray.forever` and `Ray.skipped`. On the
  [fixed five-phase source](../../penta/overview/README.md), an observed change after
  4Q occurs exactly for halting two-counter inputs.
