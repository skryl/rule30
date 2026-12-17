# A bit travels west at 0.436 cells per tick

A five-cell [Courier](../courier/README.md) packet can travel
**64,033,661 sites west in 146,800,640 ticks**. At both ends the
literal cells are `0110b`. The same fixed, ultimately periodic western
control works for both payloads, any number of hops and any cells east
of b. A separate finite itinerary lands a packet at the
[Octet](../octet/README.md) input and updates a freshly installed
receiver gate.

The fast itinerary can match every required source distance and
contact date. **Its full western strip cannot cross an already running
Octet receiver.** Lean identifies one cell that would need opposite
values. We still need a shared physical channel to turn the external
reader's selected values into a halt signal. Universality remains open.

## How the hop works

The first gate reads b in 482 ticks, returning label 10 or 4 at
displacement −160. A lane of length n followed by k spins moves
the packet another n − 1,291 − 7k sites. Each spin moves seven
sites west in sixteen ticks. A short list of stationary turns
restores label 2 or 15, whose first five bits are again `0110b`.
For the complete hop,

    westward distance = 1,451 + 7k − n
    ticks = 4,264 + 10n + 16k + sum(16,692 + 86j for each turn j)

The [Hop](../../../Rule30/TrackChimeSprintHop.lean) proof handles arbitrarily
many spins by induction. One family sets n = 148, k = 16m + 10
and uses the single finishing turn 12. For any m ≥ 0 this gives
distance 1,373 + 112m in 23,628 + 256m ticks. The speed approaches
7/16. [Repeat](../../../Rule30/TrackChimeSprintRepeat.lean) proves this limit
formula and the strict bound for this particular family of mechanisms.

## Any sufficiently distant launch site

Set D = 64,033,661 and Q = 146,800,640 = 35 × 2²².
[Four fixed settings](../../../Rule30/TrackChimeSprintClock.lean) suffice.

| Setting | Lane | Spins | Distance | Ticks |
| --- | ---: | ---: | ---: | ---: |
| Regular | 206 | 9,147,488 | D | Q |
| Short | 16,447 | 9,149,808 | D − 1 | Q |
| Last, subslot 0 | 35,255 | 9,152,495 | D | Q + 13,732 |
| Last, subslot 1 | 109,742 | 9,163,136 | D | Q + 1,062,308 |

For a payload site x, let d = x − 280. When d ≥ D², take
h = ceil(d/D) hops. Use the shorter hop exactly hD − d times at
the beginning, then ordinary full hops, then the selected last hop.
This covers d exactly. The [distance proof](../../../Rule30/TrackChimeSprintFlight.lean)
also checks the speed bounds 0.436 through 0.437 before the fixed
terminal delay.

Every [externally selected source site](../../../Rule30/TrackChimeSprintBoard.lean)
on a Cycle board is far enough, including the very first command.
For a command at tick t, the projected block begins at t + Qh.
These dates increase strictly, land on even Octet blocks and preserve
the command phases modulo 35. The three-high criterion still detects
halting on this projected stream, without a change to the source
reader or a search for extra copies.

## Arrival and the conflict

The [finite strip](../../../Rule30/TrackChimeSprintWindow.lean) has d plus
the total flight duration in cells immediately west of the five-bit
port. Its contents are independent of the payload and the continuation.
[Contact](../../../Rule30/TrackChimeSprintContact.lean) proves the packet lands
at x = 276…280 exactly 13,732 ticks into either chosen subslot.
With the appropriate continuation it actually updates the Octet
gate 830 ticks later, producing label 13 for low or 3 for high.

For a receiver already running through the flight, the problem is
visible **before** that arrival. At site −884 the final stationary
turn and the running receiver force these values.

| Subslot | Offset from subslot start | Full flight strip | Running Octet |
| --- | ---: | ---: | ---: |
| 0 | 0 | 0 | 1 |
| 1 | 2 | 1 | 0 |

[Overlap](../../../Rule30/TrackChimeSprintOverlap.lean) rules out this exact
strip even with arbitrary cells beyond it. [Link](../../../Rule30/TrackChimeSprintLink.lean)
only assumes the right live aperture values, including silence
between command highs. That weaker condition remains open.

## Replay

```sh
make orbit_fast preload_fast
python -m research track_chime_sprint
python -m research track_chime_sprint --setting 3 --hops 2
SPRINT_FULL=1 python -m unittest discover -s tests -p test_track_chime_sprint.py
```

The raw default uses m = 500. Changing only site 57,653 switches
the payload delivered to site 280 at tick 151,628. The replay checks
both labels at the receiver and its restored western continuation.
The much larger clocked hops are proved symbolically in Lean.
The Python arithmetic checks their settings and itineraries.
