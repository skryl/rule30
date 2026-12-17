# First mismatch at a physical append station

[Shuttle](../shuttle/README.md) returns with an external cursor.
Here a real Rule 30 front reaches a pair of stationary sensors.
Their first mismatch completes the append. The two cells stay
143 sites apart. Both are in the unmodified Rule 30 row.

**The observer chooses where to place the pair.** It retains the
pop origin, locates both edges of a growing interval at alignment
and uses program constants to select the station. Address scans,
pop decisions and command recognition remain external. This gives
no input-independent detector of halting. The same mismatch occurs
at many other positions and times.

## The two edges

For the installed [Ring](../ring/README.md) row with launch index s,
the rightmost mismatch between sites i and i+143 is at i = 6.
The entire tail to its right repeats with period 143. The leftmost
one is at −2(32s+1). During each ordinary tick the mismatch travels
right one site and the one travels left one site. In a row t ticks
later, let L and R be these two new positions. Then

```
W = R − L − 8 = 64s + 2t.
```

The [front](../../../Rule30/CompassBeamFront.lean) proof compares the row
with its spatial translate. Left permutivity preserves a rightmost
difference at exactly unit speed. [Width](../../../Rule30/CompassBeamWidth.lean)
gives the span and the first arrival at every site to the right.
[Measure](../../../Rule30/CompassBeamMeasure.lean) bounds both searches
by a radius determined by the measured tap index k. A first one
from the left and a first mismatch from the right suffice.

## Placing the sensors

Start ordinary coordinates at the pop, just before the append.
No station is needed for an empty appendant. If a survivor remains,
follow the moving first-clearance search until the physical empty
line at ray 2 is high. Measure W there. On an empty survivor measure
immediately. With S = 16^k and the same B and H as Shuttle, use

| Survivor | k | W | First sensor |
| --- | --- | --- | --- |
| Empty | Pop result address | 64 · 13 · S | 6 + (B(v) − 12) · (W / 26) |
| Nonempty | Last surviving address | 64 · 208 · S | 6 + H(v) · (W / 208) |

The second sensor is 143 sites farther right. Both placements are
strictly ahead of the current front. The proof in
[Probe](../../../Rule30/CompassBeamProbe.lean) checks the first mismatch at
the exact required tick, including absence at intervening ticks.
[Write](../../../Rule30/CompassBeamWrite.lean) proves the resulting command
returns at the same time as Ring. [Check](../../../Rule30/CompassBeamCheck.lean)
gives a bounded Boolean observation.
[Trial](../../../Rule30/CompassBeamTrial.lean) transfers every marked launch
for every three-entry source program.

The same span can cover different prefixes. For example, 10 and 11
give the exact same W at alignment. The placement still retains
information through the chosen origin. The lower bound in
[Shuttle](../shuttle/README.md) applies when only the moving row
and a saved state are available.

## Replay

```sh
lake build Rule30.CompassBeamTrial
python3 -m unittest discover -s tests -p 'test_compass_beam.py'
python3 -m research compass_beam --word 10
python3 -m research compass_beam --word 11
python3 -m research compass_beam --word 1 --steps 3
```

The sample program appends 0 on line 0. These full initial patches
were replayed with AVX-512. Coordinates below are absolute, measured
from the initial launch. All times are ordinary ticks.

| Input | Pop | Alignment | W | First sensor | Return |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 | 32 | 2,592 | 212,992 | 1,557,542 | 1,557,536 |
| 11 | 224 | 1,760 | 212,992 | 1,557,734 | 1,557,728 |
| 1 | 96 | 96 | 13,312 | 97,382 | 97,376 |

The replay samples the full bounded interval at alignment and
monitors the chosen pair every tick. It advances the exact
periodic upper suffix in moving coordinates. The endpoint, tap
and control readings are also checked with independent light
cones. Only then are the results compared with source execution.
