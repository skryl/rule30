# A local pulse train replaces the head timer

The observer can now read a queue command on the **first disagreement**
at its selected column. The pulse train at that very cell then supplies
the delay for a pop. An ordinary zero needs 265 subsequent arrivals.
A one needs 529. An empty tape needs 133 and will report empty again.

This removes the adjustable head timer from
[Drum](../drum/README.md) during execution. The tail delay still
runs when a high appends data. Initial loading still sets the first
column and the initial tail delay.

**The pulse train uses a separate finite-state observer at each
site.** These flags are computed from actual Rule 30 cells. They
are not additional physical bits found in the binary rule.
The observer occupies a growing region. Most expiries are unrelated
to the program. The marker that selects the program's path and the
tail timer remain external. Rule 30 universality is open.

## Where the pulses come from

The initial row is unchanged from [Cone](../cone/README.md).
Let D be the first blank just beyond the header's final one.
Track the real voltage of column D at every tick. Pass each
sample east by one site per tick in the auxiliary layer.
At tick n, launch a new flag at site D + n. It stands still and
compares its local voltage to each arriving reference sample.

Each active flag starts with label zero. A disagreement ends its
life. Each eastbound light ray carries one more auxiliary bit,
initially false. An expiry sets that ray's bit forever. A flag
that survives a comparison on a previously marked ray increments
its label modulo three. The auxiliary update only needs the
current site and its immediate western neighbor.

For n positive, write n as an odd number times 2^j. The flag
expires on ray j of the dyadic register. Every lower register ray
was marked earlier, and there are no marks between register rays.
So the label at expiry is exactly **j modulo three**. Neither the
flag nor the moving marker factors a number or looks up a ray.

## Which pulses are commands

The observer starts at the first opening and waits there for its
flag to expire. Interpret the label relative to D modulo three.

| Label relative to D | Command | Incoming period on this ray | Further arrivals to count |
| --- | --- | ---: | ---: |
| 1 | High | Q | 529 |
| 2 | Low | 2Q | 265 |
| 0 | Empty | 4Q | 133 |

Q is the old head delay. It is useful in the proof and is never
supplied to the executing observer.

After expiry, travel east on its light ray. Count every active
flag that reaches this ray, including flags about to expire.
After the count is complete, only a high needs more work. For
each bit of the current appendant, run two tail transfers on
zero or three on one, stretching the tail delay eightfold on
the last transfer. Keep moving east during these transfers.

Now hold the new column. Its flag is still alive. Wait for
expiry and repeat. Each new expiry is farther west in moving
coordinates, so the path has only two speeds, zero and one.
There are no jumps and no repeated measurements of a delay.

## Why the arithmetic works

For launch n, every ray strictly east of the first differing ray
agrees with the initial row in coordinates moving east at speed
one. A rightmost difference keeps moving east at that speed.
Thus the sampled column agrees exactly with the delayed reference
until the instant the differing ray arrives.

The first contact with register ray j occurs at launch 2^j.
The active flags reaching it are precisely launches divisible
by 2^j. At a command the index has the form

```
D + 7 + 3 × command number + depth
```

Depth is zero for high, one for low and two for empty.
Consequently the counter waits 529Q, 530Q or 532Q respectively.
These are exactly the three gaps demanded by Drum before a real
appendant. Empty needs no tail operation, even for later visits.

## Replay

```sh
python -m research track_chime_sieve --count 3
python -m unittest discover -s tests -p 'test_track_chime_sieve.py'
```

The [SIMD runner](../../../native/track_chime_sieve.cpp) advances every tick of
the raw suffix and the observers on 127 rays for four independent
input rows. [Python](track_chime_sieve.py) supplies only the seed,
first opening, tail delay and table to each lane. It checks the
answers against the cyclic tag system after the run.

On input `1` with sole appendant `0`, the three selected events are

| Opening | Expiry tick | Ray coordinate | Label | Result |
| ---: | ---: | ---: | ---: | --- |
| 165,675,008 | 165,675,061 | −39 | 0 | High |
| 1,308,622,848 | 1,308,622,910 | −48 | 1 | Low |
| 10,200,547,328 | 10,200,547,401 | −59 | 2 | Empty |

Here D is 14. The labels in this replay are absolute. The other
three jobs return high, high, high for appendant `1` from `1`,
and low, empty, empty from `0` with either appendant.

## Lean proof map

* [Pulse](../../../Rule30/TrackChimeSievePulse.lean) gives the local
  auxiliary update and its two boundary conditions.
* [Tap](../../../Rule30/TrackChimeSieveTap.lean) and
  [Rank](../../../Rule30/TrackChimeSieveRank.lean) prove the marking law,
  the labels and the exact train of active flags.
* [Field](../../../Rule30/TrackChimeSieveField.lean) and
  [Result](../../../Rule30/TrackChimeSieveResult.lean) instantiate the
  unchanged physical row and the fixed interpreter.
* [Beat](../../../Rule30/TrackChimeSieveBeat.lean),
  [Path](../../../Rule30/TrackChimeSievePath.lean) and
  [Route](../../../Rule30/TrackChimeSieveRoute.lean) prove the causal handoff
  and event-driven readout. `Sieve.oneDelay` relates an empty report
  to halting of any finite two-counter program on the
  [fixed five-phase source](../../penta/overview/README.md).
