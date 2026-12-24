# A stationary receiver with no requested tap addresses

The [Beacon seed](../beacon/README.md) now feeds a stationary external
controller. Site zero supplies a single startup bit. A regular network
of comparisons then sends a message to site zero every six ordinary
ticks. The controller uses those messages, fixed cyclic rules and two
reflectors to process arbitrarily many queue commands. It needs no
separate input, numerical width, tap address or absolute date.

[Result](../../../Rule30/QueueDialKiteResult.lean) proves that a
**selected** message of color 2 arrives exactly once if the fixed
five-appendant source empties, and never at a selected date if the
source runs forever. This applies to all compiled CM2 instances.

**The observation network is external.** Its moving latches and
reflector separations use unbounded space. The receiver selects
commands from many other packets, including other packets of color 2.
The physical Rule 30 field receives no feedback. The construction
does not implement the network in Rule 30 or prove universality.

## The read-only network

[Track](../../../Rule30/QueueDialKiteTrack.lean) starts a comparison
at every nonnegative even site 2s at tick zero. The comparison moves
one site west per tick, reading two adjacent sites at each stop,
right then left. It ignores all zeros up to the first one. This
finds the rightmost one in the moving field.

After the leader, compare each right site with 1 and each left site
with 0. This alternating reference comes from the westernmost edge
of the ordinary single-one orbit. After z additional ticks the two
reference sites lie at moving offsets −2z and −2z − 1.

* The first disagreement sends a flash. Leave a single latch on
  its east-moving ray. The comparison launched two sites farther
  east meets the same latch one tick later.
* Count previously marked sides modulo three. At the first
  disagreement, send the incoming count along the comparison.
  Only then set the latch. The message continues west to the scout.
* A scout departs site zero at startup. It moves west at speed 1/2.
  Every fourth tick it forwards the message at its own position
  back east at full speed. A blank also travels as a message.

At startup tick D, the scout is at zero. At D + 4t it is at −2t.
The message then reaches site zero at **D + 6t**.
[Transit](../../../Rule30/QueueDialKiteTransit.lean) gives the
geometry. [Return](../../../Rule30/QueueDialKiteReturn.lean) proves
the one-step return recurrence and absence of message collisions.
The eastward latches, westward comparisons and return messages can
occupy independent lanes.

## Why the color identifies the command

Let B = body(input), K = D/2 and H = 8ⁿ at zero-based command n.
The moving single-one orbit age compared by lane s is B − K + s.
At the scout the lane has s = K + t, so the age is B + t. The
[Pin schedule](../pin/README.md) hits B + t = H · (body(v) + 4) for
the current word v. The exact power of two dividing this age has
the following exponent.

| Current word | Exponent | Color | Action |
|---|---:|---:|---|
| Starts with 1 | 3n + 1 | 1 | Pop and append |
| Empty | 3n + 2 | 2 | Report |
| Starts with 0 | 3n + 3 | 0 | Pop only |

[Rank](../../../Rule30/QueueDialKiteRank.lean) proves that each
exponent selects a unique first disagreement. As the exponents
increase, these rays lie progressively farther west.
[Mark](../../../Rule30/QueueDialKiteMark.lean) proves that the lower
rank i has already flashed if the scan has covered at least 2ⁱ
earlier lanes. [Color](../../../Rule30/QueueDialKiteColor.lean)
then counts every lower ray exactly once.

[Timing](../../../Rule30/QueueDialKiteTiming.lean) proves that t is
at least 3H + 1. This allows the comparison to reach the needed ray.
For a low command the preceding rank needs 4H earlier lanes. When
K ≥ H, startup supplies enough. Otherwise the original word fits in
n symbols, hence B < H and a low needs B + t ≥ 8H. Both cases
give K + t ≥ 4H. This extra startup interval explains why the
comparison network runs from physical tick zero.

## The external timers

The stationary receiver runs one virtual step per six physical ticks
after startup. It takes its first command at virtual step four.
[Clock](../../../Rule30/QueueDialKiteClock.lean) replaces both
numerical width updates with motion in the external lanes.

The rear marker starts on physical tick zero at speed 1/7. The
startup bit sends a chaser at 1/6. They first meet at distance D,
so a round trip takes 2D virtual steps. The [Beacon rear
protocol](../beacon/README.md) handles every subsequent append.

The front reflector initially sits at distance one. At command entry
a low uses twelve round trips and a high uses eleven. Release a
marker at entry and chase on the final return. The marker moves
at speed 1/4 on a low and 4/15 on a high, in virtual units. Both
produce a new reflector at eight times the old distance, by the
time the next request can reach it. The old distance can be
discarded. [Path](../../../Rule30/QueueDialKitePath.lean) matches
each externally selected command with the original queue schedule.

## Replay

```sh
lake build Rule30.QueueDialKiteResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_kite
python3 -m research.queue_dial.kite.queue_dial_kite
```

The packed replay advances the physical field, both sides of every
active comparison, latches, scout and return traffic one ordinary
tick at a time. Only a finite prefix is simulated. A scalar replay
checks individual lanes on small cones. A separate tag interpreter
checks the selected messages and dates.

On input `1` with the single rule `0`, the native runner checks all
1,505 rows through the halt at tick 1,504. With rules `01, ε, ε`,
the first high at tick 28 generates a low and high, read at 2,656
and 3,808. The halt arrives at 12,256. The longer run cross-checks
98 complete rows with the native runner. The indefinite guarantees
are from the Lean proof.
