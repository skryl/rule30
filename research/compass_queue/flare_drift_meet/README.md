# An input catches the moving Drift reader

Take any finite binary word and write one physical cell per letter in
an otherwise periodic row. Run Rule 30 without further changes. If
letter **p**, numbered from one, is the first high, then

* [Drift](../flare_drift/README.md) reads the ordinary pair
  `01` and its singleton `1` on every lap before lap 2p.
* On lap 2p a moving probe goes high. It was low on all earlier
  trials. The probe at tick t is at site 597+t−15, fifteen sites
  behind the moving origin.
* Site **2** completes its first **00** at tick **1194+1716p**.
  Every earlier sample matches the original eleven-tick clock.

With no high input the entire row is the original periodic orbit,
so every trial stays low and site 2 never reads 00. For a word
of length n there are n distinct first dates and a silent case.
The installer writes **every** letter. It never finds the first high
or prepares a different timing strip.

## Geometry and control

Use the [Flare](../flare/README.md) background with bit
`bit(38+j)` at j. Write the complement of letter p at x=597+858p.
This is a westbound pulse crossing an eastbound reader. The input
launches the pulse. The reader does not create it by emptying a queue.

The first active pin forms a ten-bit profile after 33 ticks. The
profile alternates between two words, moving 13 sites west every
26 ticks, regardless of what follows the first pin's protected interval.
On the same orbit, for **each** i from 1 through p, it writes a high at

    tick   572i + 11
    site   593 + 858(p−i) + 572i

For a fixed q = p−i the sites 593+858q+572j at ticks 572j+11 were
low at all earlier trials j. At i=p this is the moving Drift probe.
The westward route and all the eastward probes share one trajectory.

Three diagnostic runs test whether the value matters. In each, invert
just one cell on a separate copy. The detector still runs from tick zero.

1. Flip **any** of those p high contacts. Site 2 stays in phase forever,
   even if the initial word contains later high letters.
2. Flip an earlier low at a trial i on a lane q with q+i<p. The first
   00 now ends at 1194+1716(q+i).
3. On the single blank orbit, a change at any of the same sites and
   dates produces the corresponding report. This includes arbitrary
   delay without increasing the starting patch.

## Reproduce

`python3 -m research compass_queue_flare_drift_meet 0011` gives a first signal
at trial 3 and a first 00 ending at 6342. The first three switches are

| Tick | Site | Original | First 00 after one flip |
| ---: | ---: | ---: | ---: |
| 583 | 1165 | 0 | 2910 |
| 1155 | 1737 | 0 | 4626 |
| 1727 | 2309 | 1 | Never |

[Tests](../../../tests/python/compass_queue/test_compass_queue_flare_drift_meet.py) check ordinary
orbits, earlier and later letters and interventions along the path.
The [launch and contact proof](../../../Rule30/CompassQueueFlareDriftMeet.lean),
[prior laps](../../../Rule30/CompassQueueFlareDriftMeetBefore.lean),
[permanent veto](../../../Rule30/CompassQueueFlareDriftMeetVeto.lean),
[early release](../../../Rule30/CompassQueueFlareDriftMeetForce.lean) and
[literal encoding](../../../Rule30/CompassQueueFlareDriftMeetWord.lean)
cover unbounded input lengths. The raw four-pin keys observed in the
replay change from 15 and 0 to 15 and 8 at the crossing. This result
does not assert that the changed keys keep executing the original
two-bit computation after the pulse.
