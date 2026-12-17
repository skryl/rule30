# An alternating patch with its own startup signal

**One fixed site now starts the reader.** Site zero changes value
for the first time at exactly the required launch tick. The same
ordinary Rule 30 run supplies the calibration for every pair.
The [Point controller](../point/README.md) can therefore start
without a supplied length, a provisional walk through the queue or
a second orbit. Each command uses one adjacent pair.

**Selection is still external.** A reader counts ticks, tracks
the leftmost initial high, scans for calibration marks, schedules
moving contacts and applies the branching rule. These observations
include more than the two command cells. The startup change occurs
for every input, including nonhalting inputs. A high on the selected
eastern cell means halt. Many other highs are unrelated to halting.

## Install the input directly

Encode each one as the octal digit 3 and each zero as 5, first digit
least significant. Let N be this integer, zero for the empty word.
For a nonempty word, set the even sites from e = 1−N through zero
high. For the empty word set only site 1 high. Leave both tails
zero. There is no preliminary evolution.

| Input | N | Initial nonblank interval | Bits | First change at site 0 |
| --- | ---: | --- | --- | ---: |
| empty | 0 | 1 | 1 | 1, rising |
| 1 | 3 | −2 to 0 | 101 | 4, falling |
| 0 | 5 | −4 to 0 | 10101 | 6, falling |
| 01 | 29 | −28 to 0 | 15 highs alternating with 14 lows | 30, falling |

The width grows exponentially with input length. Every input has
its own trajectory. Equality between two complete future rows,
even after translation, forces equal tapes, times and positions.
To see why, the blank east tail allows a unique rewind through Rule
30 by left permutivity. The leftmost pair initially reads 10, but
reads 11 after every positive number of ticks. Two rows cannot meet
after different amounts of evolution.

## The two jobs of the stripe

In coordinates moving right one cell per tick, the update at y
is the old value there XOR the OR of the next two cells to its east.
Inside the alternating interval all cells except the eastern end
flip at every tick. The two sites immediately west of e also flip.
These two traces agree exactly with the corresponding traces west
of a solitary high. Induction then gives agreement at **every**
depth strictly west of e in that frame.

In laboratory coordinates site zero stays unchanged until tick
B = 1+N. At that tick the pair at sites −1,0 already encodes the
first symbol. This fixed contact is optional. The replay always uses
a later copy to allow time for calibration.

## Calibration on the running row

At station i use F = 8ⁱ. Measure depth west from the moving mark
e+t on row t. The mark is a coordinate reference and need not be
high at every tick.

1. At tick 2F find the nearest high strictly west of the mark.
   Record its depth d.
2. Beginning at tick 3F watch depth d−1. Record the delay L until
   its first high, counting a high at 3F as zero.
3. Count how many 2F epochs have occurred strictly before the first
   change at site zero. This count is exactly the input length.
   Initialize the spacing U to eight raised to that count.

The first two steps run in parallel with startup and execution.
The delay satisfies L < 2F. The station is ready before the next
station starts, and before its own command contact. For the first
six stations the depths are 3, 7, 16, 27, 36 and 41, each with
delay zero. A zero delay cannot be assumed at every scale. See
[the later calibration example](../twins/README.md).

Begin at logical launch n = 0. At tick T = B+n+L+4F read the two
cells at e+T−d and e+T−d+1 in that order.

| Pair | Command | Next launch |
| --- | --- | --- |
| 00 | One | n+4F+K×U |
| 10 | Zero | n+2F |
| 01 or 11 | Empty | Stop |

K is the octal encoding of the current appendant. On a one multiply
U by eight for each appended symbol. After each nonempty command
advance to the next cyclic rule and the next station. The program
affects this selection process. The input alone determines the
entire physical evolution.

## Example

For input 1 and the single rule appending 0, the mark starts at
−2. Startup occurs at tick 4, with one prior epoch at tick 2.
Thus U = 8. The first branch chooses K = 5 and the next launch
is 4+5×8 = 44.

| Command | Station ready | Launch n | Tick T | Sites | Raw pair |
| --- | ---: | ---: | ---: | --- | --- |
| Read the initial one | 3 | 0 | 8 | 3,4 | 00 |
| Read the generated zero | 24 | 44 | 80 | 71,72 | 10 |
| Selected empty | 192 | 60 | 320 | 302,303 | 01 |

## Verification

```sh
python -m research track_chime_ribbon
python -m unittest discover -s tests -p test_track_chime_ribbon.py
lake build Rule30.TrackChimeFrostFlightRibbonResult
```

The [native runner](../../../native/track_chime_ribbon.cpp) advances one exact
moving band using scalar, AVX2 or AVX-512 updates. The replay allows
128 cells west of the moving mark and a finite tick budget. The
[controller](track_chime_ribbon.py) gets the measured epoch count
and the queried pairs. It sends only a station index and logical
launch on each request. A separate source check follows execution.
The [tests](../../../tests/python/track_chime/test_track_chime_ribbon.py) compare accelerated
and scalar results on all 31 tapes through length four and verify
short traces against full light cones.

* [Input](../../../Rule30/TrackChimeFrostFlightRibbonInput.lean),
  [Clock](../../../Rule30/TrackChimeFrostFlightRibbonClock.lean) and
  [Distinct](../../../Rule30/TrackChimeFrostFlightRibbonDistinct.lean)
  prove the fixed-site trigger and separation of trajectories.
* [Wing](../../../Rule30/TrackChimeFrostFlightRibbonWing.lean) and
  [Boot](../../../Rule30/TrackChimeFrostFlightRibbonBoot.lean) transfer
  all contacts and derive the initial spacing.
* [Reference](../../../Rule30/TrackChimeFrostFlightRibbonReference.lean)
  and [Contact](../../../Rule30/TrackChimeFrostFlightRibbonContact.lean)
  prove the unique two-stage calibration from actual cells, the
  raw pairs and their ordering after calibration and startup.
* [Walk](../../../Rule30/TrackChimeFrostFlightRibbonWalk.lean) and
  [Result](../../../Rule30/TrackChimeFrostFlightRibbonResult.lean) prove
  unique selected output and equivalence to halting for every
  cyclic table, including the [fixed interpreter](../../penta/overview/README.md).
  This remains an external observer theorem.
