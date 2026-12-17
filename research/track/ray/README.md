# A pair moving west reads the Queue edge

Every tick, start at the easternmost high of the [Needle](../needle/README.md)
orbit. Inspect that bit and its western neighbor. On the next tick move
the window one site west. Keep going while both cells are high. When
the pair is interrupted, inspect the eastern bit first.

[Lean proves](../../../Rule30/TrackRayResult.lean) that the index of this first
low gives exactly the edge position the external controller needs.
Every live raw command also has two real, complementary Rule 30
contacts. They use an incoming signal from the western side and a
carrier from the eastern side.

This is **a physical trajectory with external tracking**. The trajectory
needs no edits. The observer still starts and retires scans, keeps them
in order and runs [Pointer](../pointer/README.md). A later pair can revive
after the first low. No Rule 30 mechanism is known here for ignoring
that revival, choosing the right contacts or producing a stationary
halt alarm.

## What the pair reads

Let E be the tip at the starting tick a. After d ticks read cells
E−d and E−d−1. Number the samples 2d and 2d+1 in that order. At a
common tick the windows of different scans are disjoint. All samples
are on the same Rule 30 orbit.

The first two samples compare the tip against the pair `11`. For any
later sample i, assume the initial row agrees with the template down
to depth i−1. The bit originally at E−i moves east through zeros to
the left input of a Rule 30 update. Its right input is sample i−2,
which is high. The output is the complement of the original bit.
The first discrepancy is therefore the first low in this scan.
See the [update identity](../../../Rule30/TrackRayView.lean) and the
[first-interruption proof](../../../Rule30/TrackRaySweep.lean).

The first low at index D is available at tick a + floor(D/2). Its
moving edge coordinate is the original tip at tick zero minus D.
Different scans can finish out of order. The replay holds results
until earlier scans have finished. Its external controller advances
in logical ticks, so this buffer may delay the time a report becomes
available. Neither the buffer nor the number of active scans has an
assumed constant bound.

## Two live contacts per command

Take any nonempty initial tape, cyclic program and live command k.
Let F = 8^k. Let t be the logical tick of that command's launch on
the ordinary [Queue](../../compass_queue/overview/README.md) schedule. Take D equal to the
depth of the reference clock tap at rank 3k+1.

| Scan starts at | Sample D | Western input to the contact |
| --- | --- | --- |
| t + F | Head b | 1−b |
| t + 3F | 1−b | b |

The contact occurs after L = floor((D−1)/2) ticks at site E−D+L.
Its western input comes from E−D. The eastern input is at E−1
for odd D and E−2 for even D. It is respectively high or low.
Every cell strictly between these entrances is zero at launch.
The [contact proof](../../../Rule30/TrackRayGate.lean) verifies the three
actual inputs just before the update and the XOR output. Either
entrance can be edited for a diagnostic without changing this law.
Only the western rail carries the variable command bit. The carrier
polarity is fixed by the depth.

For odd D the output is sample D. For even D the output is the
complement of sample D one tick earlier on the same eastward ray.
The two observed outputs are complementary in both cases. Each
flight has k ≤ L ≤ 2F. The [command theorem](../../../Rule30/TrackRayRun.lean)
applies to every live head, including data appended during execution.
It does not install a physical selector for rank 3k+1.

## Exact quantifiers for the fixed interpreter

For every two-counter program and initial configuration, use the
fixed eight-rule Twin interpreter and the same blank-tailed input
as Needle.

* On a halting source there is exactly one logical report tick n.
  The scans through n finish by tick initial age + 2n. This is an
  upper bound for receiving observations, without charging for
  processing them. It is not a physical alarm time.
* On a nonhalting source there is no report for any logical tick or
  observation horizon. Every command has the complementary physical
  contacts above. Their flight distances grow without bound.

## Replay

```sh
make orbit_fast
python -m research track_ray
python -m unittest discover -s tests -p 'test_track_ray.py'
lake build Rule30.TrackRayResult
```

The scalar and accelerated runs agree through 33,000 logical ticks
for the cyclic rules `0` and `10`. The first generated command in
both cases uses depth 17 and an eight-tick flight.

| Tape | First and third starts | Actual XOR outputs | Logical report | Observations ready |
| --- | --- | --- | --- | --- |
| 01 | 2507, 2635 | 1, 0 | 32715 | 32735 |
| 11 | 19785, 19913 | 0, 1 | None through 33000 | — |

The harness checks every observed edge against an independent spatial
scan. It also verifies the two raw incoming paths, the last three input
bits and all four edited entrance combinations in finite cones. Only
the unedited trajectories enter the controller.
