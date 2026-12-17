# An external observer with local messages and a fixed output

[Mesh](../../../Rule30/TrackMeshResult.lean) replaces the ordered sweep buffer
in [Station](../station/README.md). It follows the live orbit with a row
of auxiliary cells. Each cell reads its own Rule 30 bit and exchanges
messages with its neighbors. Multiple sweeps can be in flight at once.
The final output is a pulse on the **auxiliary channel at lab site zero**.

This is still an external observer. Its cells store flags, transform
messages and reflect signals under their own transition rules. They
run twice per Rule 30 generation in a frame moving east. An inward
message can advance three lab sites east in one generation. Neither
that motion nor the extra state is supplied by the original Rule 30
orbit. In particular, the theorem makes no claim about the value of
the Rule 30 bit at site zero when the observer fires.

## What is certified

For every cyclic tag program and nonempty initial tape, the
[protocol](../../../Rule30/TrackMeshFixed.lean) emits a pulse iff the source
halts. For the fixed eight-rule Twin interpreter this holds for every
encoded two-counter program and initial configuration. A halting run
produces exactly one pulse. A nonhalting run produces none, for all time.

Lean verifies the event protocol, including which raw samples it uses,
local sweep updates, cancellation, travel time, timer reuse and readout.
[The replay](track_mesh.py) implements a sparse array of finite-state
cells for each fixed cyclic table. Lean does not verify the Python
code or a refinement from a separately specified cellular automaton
to the event protocol.

## Following a live sweep

Let b be the initial eastern tip of the finite input. Use auxiliary
depth d, counting west from the moving tip, and two microticks per
generation. A sweep starting on logical tick a reaches depth d at

```
T = 2a + d
raw generation = floor(T / 2)
lab site = b + floor(T / 2) − d
```

The [sampling identity](../../../Rule30/TrackMeshTime.lean) gives precisely
the [Ray](../ray/README.md) bit at index d. A passing high sends the
sweep one cell outward. The first low terminates it. A first-ever
termination at an unoccupied site sets the local occupancy bit and
makes a fresh pulse. The same finite initial marks are used as in
Station.

The front marker holds the cyclic phase. The next sweep reaching it
moves the marker to the next occupied site, where the raw bit gives
the head. On a high, follow this sweep. On a low, wait there for the
next sweep and follow that one. The selected termination is at the new
front q. Every leg [moves outward or waits locally](../../../Rule30/TrackMeshFront.lean).
No site needs to retain completed sweeps while awaiting earlier ones.

If there is no append, a fresh pulse at the selected termination
initiates the final report. Otherwise the next command can begin.
A high with nonempty rule starts the following timer at q.

## Finding two replies without knowing the rear

At the start of the write, launch a search one depth per microtick.
The first eligible fresh event sends a reply inward and a cancellation
outward. The same site sends its second reply on the next sweep reaching
it. If the write starts at a fresh event, the two replies are generated
at the waiting site itself.

Fresh events move to strictly greater depths. Thus cancellation always
reaches later candidates first. The [inhibition proof](../../../Rule30/TrackMeshInhibit.lean)
shows it is sufficient to listen for actual emitted cancellations.
[Rearming](../../../Rule30/TrackMeshRearm.lean) proves both replies are in
before completion. Residual flags at smaller depths can never see a
future fresh event. Farther away the cancellation precedes every later
query, even while the earlier search is still propagating.

## Recovering the exact write duration

For analysis only, let R be the absolute age of that first fresh
event. Call its depth d. The next passage through d is at age 2R.
Both replies return the same distance d−q. If A is the starting
microtick and U and V are the two receipt times, Lean proves

```
A ≤ U < A + 5R
V = U + 2R
```

The [lag bound](../../../Rule30/TrackMeshLag.lean) uses two facts. The write
begins at an age strictly greater than R/2. The first reply travels
back from a depth at most 2R+1. Neither bound is needed at runtime.

All the following distances are relative to q.

1. At A send a slow particle outward, moving every fifteenth microtick.
2. At U send a scout outward one step in five, moving on its first tick.
3. At V send a unit-speed pursuer. It catches the scout at distance
   R/2 and leaves a mirror there. R is even for every write.
4. The mirror is ready strictly before A + 15R/2, when the slow
   particle reaches it. The reflected reply arrives at A + 8R.
5. Let B be the fixed octal body of the nonempty appendant. B ≥ 4.
   Make 2(B−4) extra unit-speed round trips, erasing the mirror on
   the last reflection. The final reply arrives at A + 2B·R.

The [timer theorem](../../../Rule30/TrackMeshTimer.lean) yields exactly B·R
Rule 30 generations. Each site needs only finite phases, flags and
a reply count bounded by the fixed rule table. That bound can be very
large. The number of sites and the reach of the signals are unbounded.

## Returning to site zero

A terminal command starts an inward message to auxiliary depth zero.
It then travels outward, crossing lab coordinate zero at a whole
generation. If the terminal sweep was launched at logical tick n
and ended at depth q, the [arrival generation](../../../Rule30/TrackMeshRearm.lean)
is 2n + 2q + b. The receiver can simply watch the auxiliary channel
at that fixed location.

## Reproduce

```sh
make orbit_fast
python -m research track_mesh
python -m unittest discover -s tests -p 'test_track_mesh.py'
lake build Rule30.TrackMeshResult
```

For cyclic rules `0` and `10`, scalar and accelerated Rule 30 replays
agree through 66,000 generations. The values in parentheses give
microtick and auxiliary depth.

| Tape | First generated head | Mirrors | Stop launched | Auxiliary output, raw generation |
| --- | --- | --- | --- | --- |
| 01 | High at (5031, 17) | (198, 48), (18370, 2074) | (65470, 40) | 65520 |
| 11 | Low at (39587, 17) | (203, 39), (2230, 272) | None | None through 66000 |

The harness checks message locality and verifies the observed events
against a separate source execution. The local cell rule receives no
position, raw time, rank, rear distance or future deadline. The moving
tip supplies the sweep launch and the fixed site supplies the final
receiver. Cropping and verification are outside the controller.
