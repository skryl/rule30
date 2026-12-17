# Repeated acknowledgements from two record pulses and a reflection

The [Pointer theorem](../../../Rule30/TrackPointerResult.lean) replaces the
signed cursor in [Needle](../needle/README.md) by a timer whose particles
interact only when they meet. Its origin receives two record pulses,
a decision pulse and a fixed rule. It never measures a time or a
distance. It can reuse the same port for every write, even on an
infinite run.

**The timer is external.** Its particles move in a separate mathematical
medium. The Rule 30 run supplies the moving edge observations. The
observer still has to find that edge, compare unbounded positions and
perform the origin control. A physical Rule 30 gate implementing these
operations remains open.

## What is proved

[The observer](../../../Rule30/TrackPointerCausal.lean) works for every cyclic
tag program and every nonempty initial tape. It uses the same finite
patch with blank tails as Needle. A report through tick n depends
only on the edge positions observed through n. There is no appointed
command or appointed time.

For the fixed eight-rule Twin interpreter, take any finite two-counter
program and initial configuration. Encode the Twin seed using Needle.

* On a halting input, there is exactly one report time. Every write
  finishes strictly before it. This includes inputs that never write.
* On a nonhalting input, there is no report at any time. For every N
  there is a write on this run starting at some tick s ≥ N. Its mirror
  is at distance x greater than the initial age plus s. The origin
  receives the final reply at a tick later than s + 4x.

The second statement uses a [progress proof](../../../Rule30/TrackPointerRelay.lean).
Each command without a write shortens the finite live tape. Infinite
execution therefore requires arbitrarily late writes. These replies
signal completion of writes. They do **not** signal halting.

## Starting the timer without speculation

Use Needle's first and third front hits, at ticks a and c, and its
running minimum to detect record pulses. A record at a is already a
[certificate](../../../Rule30/TrackPointerArm.lean) of a high singleton. In this
case the first timer particle can depart immediately if the rule is
nonempty. Otherwise a write needs no particle before the decision at c.

A low head or empty rule completes at c. Report if the farther west
of the two hits was a record. A high head with nonempty rule v starts
the slow particle at c. It also uses exactly the first two records from
a inclusive. No provisional particle needs cancelling.

## Local timing diagram

For the proof, let R be the absolute age of the first record at or
after a. The following record has age 2R. Let C be the absolute age
of the third hit c. The origin receives the relevant pulses without
knowing R or C.

| Event | Particle action |
| --- | --- |
| Age R | Send a particle east one step every two ticks, moving on its first tick. |
| Age 2R | Send a unit-speed pursuer east. |
| Age C | Send a slow particle east, moving every third tick starting on its third tick. |
| Age 3R | The pursuer catches the first particle at site R. They form a mirror. |
| Age C + 3R | The slow particle reaches the mirror. Reflect at unit speed. |
| Age C + 4R | Receive the first reply at the origin. |

The table gives event times. C may be earlier than R. The first
particle's displacement after d ticks is ceil(d/2), while the slow
particle's is floor(d/3). The [first-contact laws](../../../Rule30/TrackPointerSignal.lean)
fix the alignment even for odd elapsed times. Channels pass through
one another except for the indicated interactions.

Pack v in base eight with earliest digit first, using 4 for low
and 6 for high. The resulting B is even and at least four. On the
first reply make B/2 − 2 extra unit-speed round trips. Erase the
mirror when reflecting the final outbound particle. This can be
the slow particle itself. The [last reply](../../../Rule30/TrackPointerTiming.lean)
arrives at C + B·R. The number of extra trips is a constant for each
rule. It can be very large. The simulator checks that the field is
empty after every completion.

At command k write F = 8^k. A high head's true next launch is
2F ticks earlier than this reply. The next first hit is 8F ticks
after that launch. The [6F margin](../../../Rule30/TrackPointerRelease.lean)
lets the observer start on the decision and still catch every head.

Lean verifies the trajectories, first meetings, timing protocol and
composition with the edge reader. It does not verify the simulator's
implementation or provide a local Rule 30 realization of the timer.

## Reproduce

```sh
make orbit_fast
python -m research track_pointer
python -m unittest discover -s tests -p 'test_track_pointer.py'
lake build Rule30.TrackPointerResult
```

For cyclic rules `0` and `10`, the scalar and accelerated backends
agree through 33,000 ticks, stopping early on the first report. The
pairs below give the tick of creation and the mirror distance in
the separate timing medium.

| Raw tape | Mirrors observed | First generated head | Report |
| --- | --- | --- | --- |
| 01 | (139, 64), (12235, 4096) | High at 2635 | 32715 |
| 11 | (137, 64), (1481, 512) | Low at 19913 | None through 33000 |
