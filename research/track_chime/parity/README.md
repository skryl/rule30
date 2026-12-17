# One bit per flight, with every latch initially clear

A single parity bit now suffices for each [westbound flight](../flights/README.md).
No break positions, freshness flags or premarked depths reach the receiver.
The same moving latches and stationary control work for all inputs, including
the empty tape. The output returns to lab site zero.

For any cyclic tag program, Lean proves the auxiliary event protocol
reports once iff the tape empties. This includes the [fixed five-rule
interpreter](../../penta/overview/README.md) on any encoded two-counter program.

**The sender and receiver use external state.** Rule 30 supplies the
actual pairs of bits along each flight. Occupancy latches, parity, motion
after an interruption, packet division, pulse reflection and the stop
output still use auxiliary rules. The raw bit at zero has no proven
halt property. Lean verifies the event protocol and its timing. It does
not verify the Python simulator or a complete cellular transition table.

## Sender

Use the same finite patch as [Online](../online/README.md), centered
at zero. Start a single high, run it for B = 1 + D(tape) generations,
then use the resulting row. D reads the head as the least significant
octal digit, using 3 for one and 5 for zero. The rightmost high starts
at B. No rule table, input length or clock markers are installed in
the sender.

At every generation n, start a flight at B+n with a clear carry.
After k generations, k starting at one, inspect cells B+n−k and
B+n−k+1, eastern first. Count depths from zero in this inspection order.
Each depth has a latch that moves east one lab site per generation.
A passing high flips the carry exactly when that latch is set.
On the first low set the latch and stop reading. Carry the resulting
bit straight west. It arrives at zero at B+2n regardless of the depth.
A flight always stops reading at or east of zero. Earlier launches can
finish later without disturbing this order.

The sent bit is the parity of the number of distinct, strictly smaller
break depths already seen. The receiver gets no other data.

## Receiver

Begin at site zero. Receive packets one, two and three of the current
station. The expected polarity starts at zero and flips whenever the
control moves west by one site. Keep a flag called hot, initially clear.
Set it permanently after the first nonempty append.

1. If the second bit differs from the polarity, the tape is empty.
   Send stop back east to zero immediately.
2. Otherwise, before the first write the head is one exactly when the
   third bit differs from the polarity. Once hot, the head is one
   exactly when the first bit equals the polarity.
3. On zero use packet three. On one use packet five. For no append,
   hand that packet and the next program phase to the next site west.
   The old station forwards every eighth packet from then on.
4. For a nonempty append, use the pulse timer below. When the reflection
   returns, hand the packet arriving that tick to the next station with
   the hot flag set. Forward every eighth packet from then on.

### Why the polarity test works

At station i the packet spacing is 2F generations, F = 8ⁱ. In the
proof let A be B plus the current launch index. The first three
packets have ages A, A+F and A+2F. A = F × (1 + D(current word)).
Breaking depths increase strictly with the number of factors of two
in an age. Write j = 3i.

| Relevant packet | Empty | Zero | One |
| --- | ---: | ---: | ---: |
| Second, all runs | j+1 | j | j |
| Third, before first append | — | j+2 | j+1 |
| First, after first append | — | j+1 | j+2 |

Each number is the count of occupied depths passed. Its parity gives
the received bit. The second packet always comes late enough to learn
all smaller depths. Before any write, at most F launches have passed
when the station begins. On a zero the third packet reaches rank at
least j+3, yet **exactly** the ranks below j+2 have been seen. The
higher ones are still clear. After a write at least half the absolute
age has elapsed since installation, so the first packet now passes
every smaller occupied rank.

## Timing a write

Let K be the octal value of the nonempty appendant. At packet five
start a temporary walk at the next station as if nothing were appended.
It uses the same parity tests, never changes the hot flag, and divides
by eight on each handoff. Its empty station sends the second and third
packets back as timing pulses. The last return clears temporary dividers.

Meanwhile at packet five the writer sends a slow signal west, advancing
one site every 8K−1 generations. At receipt of the first timing pulse
it sends a scout west, advancing on its first tick and every ninth tick
thereafter. At receipt of the second it sends a unit-speed pursuer.
Their first meeting leaves a mirror. The slow signal reaches the mirror
strictly later, reflects and returns at unit speed.

The proof sets U = F × 8 raised to the current tape length. The timing
pulses have equal travel distance and are 2U generations apart. The
mirror forms at U/4 sites from the writer. Even including every
temporary divider and the return distance, the mirror is ready in time
for K = 3, the smallest possible nonempty appendant. The round trip
lasts exactly 2K×U generations. No position or duration is supplied
as input to the timer.

## Replay

```sh
python -m research track_chime_parity
python -m unittest discover -s tests -p test_track_chime_parity.py
```

The [simulator](track_chime_parity.py) compresses the moving latches
into a bit set and skips the straight trips to zero. It then simulates
stationary dividers, messages and timer motion tick by tick. The
[flight runner](../../../native/track_chime_flights.cpp) supports AVX2 and AVX-512.
The [tests](../../../tests/python/track_chime/test_track_chime_parity.py) compare 375 short
table/input combinations against the tag model.

| Rules | Tape | Decoded heads | Auxiliary output at zero |
| --- | --- | --- | ---: |
| 0 | 1 | 10, empty | 256 |
| 1 | 1 | 111111 | none in replay |
| 10, empty | 1 | 110, empty | 2050 |
| empty, 1, empty | 01 | 011, empty | 2024 |

The first three runs share the same raw row and parity stream.
Only the external rule table changes.

## Lean checks

* [Latch](../../../Rule30/TrackChimeFrostFlightParityLatch.lean),
  [Count](../../../Rule30/TrackChimeFrostFlightParityCount.lean) and
  [Line](../../../Rule30/TrackChimeFrostFlightParityLine.lean) prove the
  initial state, latch update, parity count and ordered delivery.
* [Samples](../../../Rule30/TrackChimeFrostFlightParitySamples.lean) and
  [Head](../../../Rule30/TrackChimeFrostFlightParityHead.lean) prove the
  decoding table and flag invariant.
* [Walk](../../../Rule30/TrackChimeFrostFlightParityWalk.lean),
  [Margin](../../../Rule30/TrackChimeFrostFlightParityMargin.lean) and
  [Timer](../../../Rule30/TrackChimeFrostFlightParityTimer.lean) prove the
  temporary walk, travel budget and exact duration.
* [Run](../../../Rule30/TrackChimeFrostFlightParityRun.lean),
  [Result](../../../Rule30/TrackChimeFrostFlightParityResult.lean) and
  [Divide](../../../Rule30/TrackChimeFrostFlightParityDivide.lean) prove
  command progression, the unique halt output, the fixed source
  equivalence and delivery by forwarding every eighth packet.
