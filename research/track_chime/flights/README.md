# Every tick launches a westward flight

The [earlier packet](../frost_flight/README.md) needed an
admission schedule. On this binary row a high at the moving right
edge launches a trial **on every ordinary tick**. No launch is
excluded. When the chosen incoming flight breaks, the first later
flight to reach that same moving location passes it. That very
flight breaks at the next command's location. A flight reaches the
moving tail exactly on exhaustion, at the command visits.

Lean proves these statements for every cyclic tag table and tape.
The decoder can use only one integer per launch, the flight's
first failed half-hop. It never gets the initial length or tape.
On the [fixed five-rule source](../../penta/overview/README.md) it reports exactly when
the encoded two-counter machine halts.

**The decoder is external.** Finding a first break can require
following an arbitrarily long path. Comparing its depth, identifying
the current command and tail, selecting a write and moving a signed
cursor are observer operations. The raw run has many unrelated
breaks, including when the program never stops. An autonomous
binary alarm at a fixed site remains open.

## Building the seed

Read the tape as an octal number D, head digit least significant,
with 3 for a high and 5 for a low. Start a single one at site 15
on the blank line. Run the ordinary rule for 1+D ticks, translate
the result west by that same distance, and call this the initial
row. Both exterior tails are blank. Its rightmost high is at 15
and its leftmost is at 15−2(1+D). Different tapes yield different
finite patches. The width grows exponentially in the tape length.
The encoder does not simulate the tag program.

Every trial n starts at site n+15 on tick n. For k from one
onwards, read the pair at sites n+15−k and n+16−k on tick n+k.
Test the eastern cell first, then the western cell. Count highs up
to the first low. This count is the flight depth. A trial ending
at depth 3, for example, produces 11 at the first hop and 01 at
the second, in increasing site order.

The successful hops are real Rule 30 motion. If the two sites just
west of a high pair read a,b, the next pair reads !a,!b. An
unrelated 11 farther down the path cannot extend a flight that
has already failed.

## Recovering a tape without the length

Possible depths form a strictly increasing list starting at zero.
At a known depth s, watch two consecutive flights going strictly
deeper. The shorter of their breaking distances is the next possible
depth. This works from any such consecutive pair. It follows from
the dyadic clock, whose exponent never needs to be supplied to
the observer.

Maintain a front threshold, initially zero. Starting at launch
zero, a break right at that threshold denotes empty. A break one
possible level higher denotes low and two levels higher denotes
high. To survey the tape, ignore every append. On each live head
take the first later packet reaching the old break and raise the
front by three possible levels. The threshold at the empty read
is the starting tail.

The observer can now use the recorded launches again from zero for
the actual program. This survey and the level tests may use later
launches. The algorithm is an external reading of a finite portion
of the same orbit for each finite observation. No claim of an
online stationary event at the logical command date is intended.

## Selecting a write

At a live head, use the current appendant on a high, and the empty
word on a low. If the outgoing word is empty, select the current
launch immediately. Otherwise its octal number is 2h+1 for some
positive h. One signed position, initially zero, moves once per
launch.

1. Move right until a flight reaches the tail.
2. Hold until the next flight reaches the tail.
3. Move left until h more flights have reached the tail.
4. Move right until the first return to zero. Select this launch.

The selected flight breaks at the current head. Take the first later
flight reaching this break. It passes it and becomes the next command.
Raise the front by three possible levels. Raise the tail by three
for each appended bit. Report when a command reaches the tail.

For the timing check, let A be the current absolute age and U the
tail period. A is strictly between zero and U. At absolute age U
the cursor is at U−A. At 2U it starts moving left. At (2+h)U it
is at U−A−hU, strictly negative. Its next return to zero is at
A+(2h+1)U. The observer does not calculate either A or U.

An alternative observer waits for D exact recurrences of the moving
band between the right edge and the tail. The width of that
comparison is unbounded. The signed-position version uses only
first-break depths.

## Replay

```sh
python -m research track_chime_flights
python -m unittest discover -s tests -p test_track_chime_flights.py
```

The [native simulator](../../../native/track_chime_flights.cpp) tracks four closed
128-ray windows, testing 262,144 launches in each. It receives no
rule table, tape or selected dates. It checks every surviving pair
at every tick and rejects a flight that crosses the simulated band.
The [reader](track_chime_flights.py) uses the raw failure streams.
Tests compare a direct absolute-site evolution with both scalar and
accelerated simulation. The first three jobs below start from
exactly the same ordinary binary row.

| Rules | Tape | Observed heads | Launch of first empty |
| --- | --- | --- | ---: |
| 0 | 1 | 1, 0, empty | 60 |
| 1 | 1 | 1, 1, 1, 1, 1 | replay limit |
| 10, empty | 1 | 1, 1, 0, empty | 508 |
| empty, 1, empty | 01 | 0, 1, 1, empty | 482 |

For rule 0 on input 1, the observer selects launch 40. Launch 44
is the first later flight that reaches the break at depth 3.
It passes and breaks at depth 6 on the generated zero. Launch 60
passes depth 6 and breaks at the new tail, depth 14.

## Lean checks

* [Prefix](../../../Rule30/TrackChimeFrostFlightPrefix.lean),
  [Single](../../../Rule30/TrackChimeFrostFlightSingle.lean) and
  [Time](../../../Rule30/TrackChimeFrostFlightTime.lean) remove the
  admission check and allow translated seeds.
* [Sweep](../../../Rule30/TrackChimeFrostFlightSweep.lean) and
  [Range](../../../Rule30/TrackChimeFrostFlightRange.lean) start right
  at the first hop and prove the failure clock.
* [Install](../../../Rule30/TrackChimeFrostFlightInstall.lean),
  [Next](../../../Rule30/TrackChimeFrostFlightNext.lean) and
  [Tail](../../../Rule30/TrackChimeFrostFlightTail.lean) prove the
  finite injection, unfiltered next flight and exhaustion test.
* [Visits](../../../Rule30/TrackChimeFrostFlightVisits.lean),
  [Levels](../../../Rule30/TrackChimeFrostFlightLevels.lean) and
  [Survey](../../../Rule30/TrackChimeFrostFlightSurvey.lean) recover
  the depth ordering and initial tail from the observed stream.
* [Band](../../../Rule30/TrackChimeFrostFlightBand.lean) and
  [Reader](../../../Rule30/TrackChimeFrostFlightReader.lean) prove the
  moving-band observer. [Pace](../../../Rule30/TrackChimeFrostFlightPace.lean)
  and [Cursor](../../../Rule30/TrackChimeFrostFlightCursor.lean) verify
  the single signed position and `Flight.cursorUniversal`.
