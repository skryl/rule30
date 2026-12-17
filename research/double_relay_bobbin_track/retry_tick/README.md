# One raw bit and the current tick

At a contact the moving observer takes the current Rule 30 date and
one raw cell bit. It returns **one next date**, a flag that requests
one stationary tick, and an optional report. The controller can be
discarded after every invocation. At the next appointment the
observer needs only the new date, the bit at its own site and the
same fixed program.

[Tick.fixed](../../../Rule30/DoubleRelayBobbinTrackRetryTickRun.lean) proves
that on the fixed eight-rule encoding of a two-counter machine there
is an empty report after any given cutoff iff the machine halts.
The observer gets no input width, command number, reference orbit,
site coordinate or previous reading. It uses an **external exact clock
and timer**. The selected dates store unbounded information and the
arithmetic on them is unbounded. An autonomous fixed-site alarm
remains open.

## A clock with two fields

Let T and z be the integer and pending trit from the
[Seek reader](../retry_rail_seek/README.md). Use
z = 0 for no pending bit, 1 for false and 2 for true. Let a and a + h
be its two relative offsets, with h = P times 2 to the current rank
and a less than 2h. Let e(t) be the index of the highest set bit of
the current date, with e(0) = 0. To schedule a new pair after t, set

```
m = 1 + max(floor(e(t) / 2), e(6T + 5 + 4h))
D = 2^m
first = D² + D(6T + 2z) + a.
```

Use t = T = z = 0 initially. On receiving bit x at the first contact,
choose just one next contact

```
second = 2D² + D(6T + 2z + x) + a + h.
```

The first date has leading bit 2m, the second 2m+1. Thus either
contact reveals m, the stage and the middle field
`floor(date / D) mod D`. This [field](../../../Rule30/DoubleRelayBobbinTrackRetryTickClock.lean)
recovers T, z and, on the second date, the earlier reading x.
Use x and the newly observed bit y to perform Seek's update and
schedule the next first contact. The [controller](../../../Rule30/DoubleRelayBobbinTrackRetryTick.lean)
has no other dynamic input. In particular, it stores x by letting it
change the next appointment by exactly D ticks.

## A physical path

Start at the origin and go east one site per tick. Stay put once
between each second contact and the following first. Both contacts
of pair k, counting from zero, occur on the ray of sites t − k.
The [motion proof](../../../Rule30/DoubleRelayBobbinTrackRetryTickMotion.lean)
covers every sequence of raw observations, including perturbed ones.
`Tick.from_bits` proves that agreement on just the previously visited
cells determines the next visit.

The middle field and leading bit shift both sampling times by
multiples of 2h. The [phase proof](../../../Rule30/DoubleRelayBobbinTrackRetryTickProbe.lean)
shows that both possible choices for the second appointment see the
same bit on the ordinary encoding. Before the desired ray, the two
readings agree. On that ray they differ. This finds the location by
actual comparisons. `Tick.delivered` proves that these contacts
report every command exactly once and issue no extra reports.
`Tick.received` [traces](../../../Rule30/DoubleRelayBobbinTrackRetryTickFlight.lean)
each needed generated bit from its emission to a strictly later
contact on the same ray.

## Changing a decision moves the very next contact

[Tick.steer](../../../Rule30/DoubleRelayBobbinTrackRetryTickBranch.lean)
changes one head or late bit at its physical emission, starting
at the input boundary. Earlier rays are unchanged. The first
contact remains at the same time and place. Its inverted bit moves
the second contact by exactly D in time and space. At the changed
contact the second bit is also inverted, so the observer still finds
the target. For a late decision between low and empty strictly beyond
the boundary, `Tick.toggle` reverses the empty verdict there. No claim
is made about synchronization after the changed report.

Take the single rule appending 0, with initial tape 1. The first
three reports occur on rays 24, 29 and 37. At tick 15936, site
15899, invert the late emission for the third report.

| Ray 37 | Ordinary | One edit |
| --- | ---: | ---: |
| First tick | 19807040628614779569356947008 | 19807040628614779569356947008 |
| Second tick | 39614081257181004705231306304 | 39614081257180863967742950976 |
| Readings | 10 | 01 |
| Verdict | empty | low |

The second meeting moves west by 140737488355328 sites and occurs
that many ticks earlier. The full path consists of 76 raw contacts
through this verdict.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackRetryTickBranch
python3 -m research double_relay_bobbin_track_retry_tick
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_retry_tick.py'
```

The Python harness checks an exact return of each clipped Rule 30
row before skipping periods. It passes the rank as a period hint to
the row simulator only. Tests include direct evolution through the
first four contacts, a fresh decision at every measurement, replay
with source simulation and geometry lookups disabled, and comparison
with the earlier fixed-path reader.
