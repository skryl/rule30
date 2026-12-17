# One raw empty bit and its neighboring payload

At a selected command a **single ordinary Rule 30 bit** is high
exactly when the cyclic tape is empty. If low, the cell immediately
west gives the complement of the current head. Both samples come from
one row. The rule is the same for generated bits and initial input.

| West | East | Result |
| --- | --- | --- |
| 0 | 0 | One |
| 1 | 0 | Zero |
| Either | 1 | Empty |

The first copy is ready strictly before the next logical launch on every
live command. The second copies at consecutive commands fit ordinary
unit-speed light cones. Every command has arbitrarily late copies on the
same two eastbound rays.

**Appointment selection is still external.** The theorem requires a
command launch and a moving station. Neither is an autonomous raw
selector. High bits outside appointments occur in nonhalting runs too.
There is no fixed-site physical alarm in this result.

## Example with a generated zero

For rule 0 and tape 1 the [same unedited row](../stencil/README.md)
gives the following pairs. Each entry is tick, eastern site, then bits
in increasing site order.

| Command | First copy | Second copy | Third copy |
| ---: | --- | --- | --- |
| 0 | 0, 13, 00 | 4, 17, 00 | 8, 21, 00 |
| 1 | 44, 53, 10 | 76, 85, 10 | 108, 117, 10 |
| 2 | 60, 60, 01 | 316, 316, 01 | 572, 572, 01 |

The empty bit is already high at site 60 on tick 60. An observer
missing it there can read another copy at 316 or 572. The [one-pass
reader](../online/README.md) takes through launch 188 to distinguish
empty from the ordered break stream. It is still used to choose
appointments in the replay.

## Choosing the delay from one earlier high

For command i set F = 8ⁱ, and use the same moving ray of depth d as
the [three-cell stencil](../stencil/README.md). It is the first
discrepancy from the original singleton at reference age 2F.
Starting at reference age F, wait for the first high on the adjacent
ray immediately east. Call the elapsed time L.

For command launch n and any retry number k starting at zero, test

```
T = n + L + 4Fk
west site = T + 15 − d
east site = west site + 1
```

The eastern bit alone detects empty. The moving-frame state at and
east of d repeats after 4F. All copies therefore share the same
truth table. Once i is at least the initial tape length, the actual
seeded run contains the reference age F. The event teaching the delay
then occurs on that very run at least 4F ticks before the second copy.
Identifying the right ray and the reference start remains an observer
operation.

### A westward front sets the timing

Inspect the reference row at age F. Find the nearest high strictly
east of the selected ray. There is one at least two cells west of the
tip. If m intervening cells are zero, this high advances across them
one site west per tick, two sites per tick relative to the moving ray.
The first high in either of the two eastern neighbors arrives after
floor(m/2) ticks. This is exactly the phase in the earlier stencil.
The nearer neighbor first goes high after ceil(m/2) ticks, giving L.
The live command is still quiet there. In particular L is strictly
less than 2F.

This one-tick distinction matters. At stations 0 through 11 the
reference delay L is zero. At station 12 the [native phase
finder](../../../native/track_chime_stencil.cpp) reaches depth 86 after 137,438,953,472
reference updates. The empty triple at offset zero is 001. Its middle
bit is still low. One tick later the east neighbor of the chosen ray
is high and the adjacent pair is 11. No zero-delay assumption enters
the proof.

## Another test without a calibrated phase

At launch n imagine a pilot starting at site n+15 and moving one
site west per tick. The command ray moves one site east per tick.
Watch the two neighbors immediately east of that ray. Empty is
equivalent to either neighbor going high **before** the pilot touches
either of them. Equivalently, the bit on the moving command ray changes
before that crossing, using the tick of the earlier sample as the date
of the change.

On a live command the first such high is exactly at the crossing.
The bit of the moving ray remains the complement of the head through
that tick. For rule 0 on tape 1 the three pilot travel times are
1, 3 and 7. The first changes occur at offsets 1, 3 and 0. Only the
last one arrives early. The pilot is a geometric reference, and the
order test is an external operation.

## Verification

```sh
make orbit_fast
python -m research track_chime_twins --retries 2
python -m unittest discover -s tests -p test_track_chime_twins.py
lake build Rule30.TrackChimeFrostFlightStencilBell
```

The [replay](track_chime_twins.py) checks the actual adjacent cells at
all attempts and tests every tick through each pilot crossing.
The [tests](../../../tests/python/track_chime/test_track_chime_twins.py) compare accelerated and
scalar samples, repeated appointments and the one-tick correction.

* [Front](../../../Rule30/TrackChimeFrostFlightStencilFront.lean),
  [Gap](../../../Rule30/TrackChimeFrostFlightStencilGap.lean) and
  [First](../../../Rule30/TrackChimeFrostFlightStencilFirst.lean) identify
  the first physical wave and the earlier calibration phase.
* [Pilot](../../../Rule30/TrackChimeFrostFlightStencilPilot.lean) and
  [Race](../../../Rule30/TrackChimeFrostFlightStencilRace.lean) prove
  the early-change test and the live deadline.
* [Adjacent](../../../Rule30/TrackChimeFrostFlightStencilAdjacent.lean),
  [East](../../../Rule30/TrackChimeFrostFlightStencilEast.lean) and
  [Twins](../../../Rule30/TrackChimeFrostFlightStencilTwins.lean) prove the
  one-cell law, paired decoder, immediate and separated schedules.
* [Bell](../../../Rule30/TrackChimeFrostFlightStencilBell.lean) proves uniqueness
  per attempt and arbitrarily late selected one-bit events iff the
  [fixed five-rule interpreter](../../penta/overview/README.md) halts.
