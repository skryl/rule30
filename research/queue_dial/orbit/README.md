# One translated cell and a rear timer that resets after each write

Start with a single one on blanks at site −B, where B = body(input).
A fixed external receiver at site zero controls the [five-appendant
queue](../pin/README.md). Two bits arrive every six ordinary ticks.
The receiver retains one front reflector between commands. For each
symbol it appends, it obtains the rear timing afresh from the stream
and discards the temporary signals when they return.

[Result](../../../Rule30/QueueDialOrbitResult.lean) proves that the
receiver selects the halt pair exactly once if the compiled CM2
machine terminates, and never otherwise. The empty input reports at
ordinary tick 12.

**This is an external observation result.** Every input is a spatial
translation of the same Rule 30 orbit. The position relative to site
zero carries the entire input. Thus occurrence of a fixed pattern
anywhere in the orbit cannot distinguish these instances. The
comparison lanes, moving latches, unbounded front separation and
temporary echoes all belong to the external network. They neither
modify the field nor establish Rule 30 universality.

## Startup and the two bits

[Seed](../../../Rule30/QueueDialOrbitSeed.lean) installs no precomputed
rows. Use the [Kite](../kite/README.md) comparison on every even
site, including negative sites. Starts west of −B read only zeros.
A scout begins at the high cell and moves west on odd ticks. On the
first high at site zero, launch a full-speed westward chaser. It
catches the scout at tick 4B. Send the local pair of bits east then
and every fourth tick thereafter.

The first packet reaches zero on tick 7B. A packet of age A ≥ B
is sent at tick 4A from −B − 2A and received at B + 6A.
[Receiver](../../../Rule30/QueueDialOrbitReceiver.lean) proves the
one-step recurrence and absence of collisions. A and B label the
proof. Neither number travels in a packet.

For A positive write A = 2ⁱ(2k + 1). The rightmost disagreement of
a comparison selects rank i. Its incoming count of marked rays gives
i modulo three. The [second bit](../../../Rule30/QueueDialOrbitRecord.lean)
comes from inspecting the selected ray's own latch before setting it.

* The first bit is high if i is divisible by three.
* The second bit is high if k = 0. Call such a packet a record.

[Stream](../../../Rule30/QueueDialOrbitStream.lean) proves these
identities for every positive age. At B = 0 the first packet has
age zero and simply starts the wait.

## Command entry and deletion

Wait two packet intervals after activation. At command n with
remaining queue v, let H = 8ⁿ and R = H · 8^length(v). The packet
age is X = H · (body(v) + 2). [Dates](../../../Rule30/QueueDialOrbitDates.lean)
identifies the command.

| Queue | First bit | Record bit | Action |
|---|---|---|---|
| Empty | 0 | 1 | Halt |
| Starts in zero | 0 | 0 | Pop |
| Starts in one | 1 | Either | Pop and append |

The [front reflector](../../../Rule30/QueueDialOrbitFront.lean)
begins at distance one, and its motion uses one step per packet.
Four round trips on a one or five on a zero advance the age by 8H
or 10H respectively. Release a marker at entry at speed 1/2 for a
one or 4/9 for a zero. Chase upon the last return. First contact
installs the next reflector at distance 8H. These speeds are in
packet intervals.

## Appending without a retained rear distance

Consider the age X at the start of **each** symbol to be appended.
If the word is live then R/2 < X ≤ R, including X = R when the
queue is a single one. Thus the first record at or after X is R.
The next two are 2R and 4R. Count these pulses as they arrive.

To [reflect](../../../Rule30/QueueDialOrbitMirror.lean) an age S
about a record T, release a marker at S and chase on T. Use ordinary
ticks in this lane. The marker moves at 1/3 and the chase and return
at speed one. Contact is at distance 3(T − S). The return reaches
the receiver at age 2T − S. Immediate contact is allowed when S = T.

| Symbol to write | First reflection | Second reflection | Final age |
|---|---|---|---|
| 0 | About 2R, giving 4R − X | About 4R | X + 4R |
| 1 | About R, giving 2R − X | About 4R | X + 6R |

At both first returns the second record needed for reflection is
still ahead. At an **empty** tail the packet is the halt pair but
the receiver is writing, so it continues. Now X = 2R. For a zero,
reflect about the next record 2X to reach 3X. For a one, simply
take the second following record 4X. These are again X + 4R and
X + 6R. [Append](../../../Rule30/QueueDialOrbitAppend.lean) proves
all cases. [Queue](../../../Rule30/QueueDialOrbitQueue.lean) repeats
them for any appendant. [Path](../../../Rule30/QueueDialOrbitPath.lean)
maintains the invariant without passing a rear width between steps.

## Replay

```sh
lake build Rule30.QueueDialOrbitResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_orbit
python3 -m research.queue_dial.orbit.queue_dial_orbit
```

The forward replay moves every pulse and advances the untouched
field on ordinary ticks. The native runner checks all 775 rows
through the halt for input `1` with the single rule `0`. With rules
`01, ε, ε`, packets selected at ticks 54, 2,598, 3,078 and 6,150
yield one, zero, one and halt. Swapping the first rule to `10`
changes the intermediate reads to one at 1,926 and zero at 2,310.
Each longer run checks 102 complete rows. The unbounded results come
from the Lean proofs.
