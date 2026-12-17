# Two clocks from a growing network of dividers

[Drum](../drum/README.md) needed two adjustable delays.
[Sieve](../sieve/README.md) replaced the head delay with a
train of locally observed pulses. The second delay can now come
from every earlier writer acting as a frequency divider. No
controller has to look up a time, compute a ray address or keep
an expanding delay register after startup.

**The network is an auxiliary observer with unbounded spatial
extent.** It has its own memory, dividers, control logic and
return wire. The physical binary row still evolves under Rule 30
without edits. The stationary alarm proved here is a bit of that
extra layer. Finding the same effect in the raw binary orbit
remains open.

## What one writer does

Think of the time between incoming pulses as the current tail
delay U. The first pulse marks the next commanded visit. The train
moves through the Sieve comparison cells. A ray decides its role
on the first pulse and keeps it forever.

* If the incoming flag passes, the ray forwards the train unchanged.
* If it expires, its label identifies a high, low or empty head.
  The ray installs the corresponding writer and advances the table
  phase for the outgoing train.

The writer's filter selects a subsequence of incoming pulses.
For a high, run one divide-by-eight stage per appendant bit,
in order. A zero selects input pulse number 2, then 10, 18 and so
on. A one selects number 3, then 11, 19 and so on. Numbers start
at zero. A low passes every input. Empty selects pulse 0 and every
eighth pulse thereafter.

The selected train runs through a one-bit-wide shift register.
Advance it only when the local Sieve flag is active, including its
last tick. The register has 529 positions for high, 265 for low
and 133 for empty. Selected pulses always land on active ticks.
The full outgoing train starts at exactly the next opening and
has the correct spacing for the next write.

The crucial distinction is that the writer delays **every pulse**,
including future ones. This lets the whole sequence of earlier
writers continue supplying the changing delay. Each individual
writer has fixed capacity once the finite table is fixed. The
number of installed writers grows without bound.

## The timing identity

Let Q be the head period, U the tail period, and n the current
opening. Let D(a) be the base-eight value of an appendant a with
zero digit 2, one digit 3, first digit least significant.

| Command | First filtered pulse | Shift duration | Outgoing spacing |
| --- | --- | --- | --- |
| High with appendant a | n + D(a)U | 529Q | 8^length(a) × U |
| Low | n | 265 × 2Q | U |
| Empty | n | 133 × 4Q | 8U |

Time, Q and U are variables in the proof. The operating components
use only arrivals and stored finite states. The reference prefix
has one divide-by-two stage per unit of its initial width, one
fixed stage discarding the first 76 pulses, and one divide-by-eight
stage per literal input bit. There is room for these operations
before the first writer, allowing at most two stages per ray.

## Alarm at the origin of the observer

Only the first pulse to install an empty writer sets the auxiliary
return bit at that location. On subsequent ticks the return shifts
one cell west. The new writer keeps generating further opportunities
for later writers. On a halting input the return bit at auxiliary
site zero is high again after every finite cutoff. On a nonhalting
input it is never high.

For the [fixed five-phase source](../../penta/overview/README.md), this holds uniformly
for every finite two-counter program and starting configuration.
It does not use an instruction budget or a precomputed stopping
date.

## What Lean checks

* [Train](../../../Rule30/TrackChimeDividerTrain.lean) and
  [Delay](../../../Rule30/TrackChimeDividerDelay.lean) prove the modulo
  counters and the shift register driven by actual active flags.
* [Gate](../../../Rule30/TrackChimeDividerGate.lean) and
  [Contact](../../../Rule30/TrackChimeDividerContact.lean) prove the exact
  phase and spacing of **all** future outgoing pulses.
* [Latch](../../../Rule30/TrackChimeDividerLatch.lean) and
  [Age](../../../Rule30/TrackChimeDividerAge.lean) prove which rays install
  writers and that no command is skipped.
* [Load](../../../Rule30/TrackChimeDividerLoad.lean) proves the finite
  prefix supplies the entire initial train.
* [Alarm](../../../Rule30/TrackChimeDividerAlarm.lean) gives
  `Divider.observed`, `Divider.universal` and `Divider.skipped`.
  The last two refer to the auxiliary bit `Divider.echo`.

These are proofs about streams, the local component recurrences,
their composition and the return path. They do not compile the
extra electronics into a single binary Rule 30 cell rule.

## Native replay

```sh
python -m research track_chime_divider --count 3
python -m unittest discover -s tests -p 'test_track_chime_divider.py'
```

The [native network](../../../native/track_chime_divider.cpp) accepts only four
packed initial rows, their one input bit and their one appendant bit.
The visit limit is a reporting cutoff. There is no opening date,
delay or list of addresses in the input. For these fixtures the 21
binary dividers are batched into a bounded counter. Each installed
writer keeps a circular register with its exact number of slots.
The [SIMD kernel](../../../native/track_chime_flags.hpp) advances all ordinary Rule 30
ticks and all Sieve flags, including ticks with no selected pulses.
Its 127-ray band suffices for the three visits.

| Input | Appendant | Writer labels | First auxiliary alarm sent | Return due at zero |
| --- | --- | --- | ---: | ---: |
| 1 | 0 | High, low, empty | 10,200,547,401 | 20,401,094,743 |
| 1 | 1 | High, high, high | — | — |
| 0 | 0 | Low, empty, empty | 1,275,068,474 | 2,550,136,904 |
| 0 | 1 | Low, empty, empty | 1,275,068,488 | 2,550,136,918 |

The [wrapper](track_chime_divider.py) derives the return dates
from measured event positions at one cell west per tick. It does
not simulate the empty space along that auxiliary wire.
