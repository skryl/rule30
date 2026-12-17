# Exact stationary reports on the open Swift receiver

The [open phase controller](../../../Rule30/PentaTollSwiftBootSoloPhase.lean)
reads site 220 every P = 69537 ticks and keeps a one-bit register q.
For **each** of its sixteen transition tables and each requested
pair (q,b) there is one ordinary Rule 30 spatial detector at a fixed
location. [Sync.fires](../../../Rule30/PentaTollSwiftBootSoloSyncPlate.lean)
proves the following equivalence for every finite eastern input
and **every** tick t.

* The detector matches at t.
* For some j, t = Pj, the register on turn j is q and the actual
  site-220 pickup on turn j is b.

This holds independently of any queue assumption. No counter,
knowledge of the input or absolute date goes into the test.

## A single spatial word

The detector spans sites −34306 through 220 inclusive. Its 34527
bits are the corresponding slice of the installed receiver with
the requested register and pickup. The entire interval up to 207
is restored on every turn. Site 208 distinguishes the two register
values and 220 gives the pickup.

To exclude a match at any other tick, first consider a clock with
forty fixed relative readings of site −5590. On an arbitrary row
matching the spatial word, complete the right side by copying all
sites from 220 onward into the eastern half of a fresh installation.
This preserves every site at or east of −34306. The last clock
reading is at offset 28711. Even a reading at offset 28716 is
determined entirely by these preserved sites. Thus the original
row must pass the clock test too.

## The forty readings

[Sync.timed](../../../Rule30/PentaTollSwiftBootSoloSync.lean) proves that
every open launch has a dark interval and unbroken period-101
stock at this site, for arbitrary eastern half-rows. The clock
accepts the following simultaneous conditions on the offsets
from a candidate t.

| Offsets | Required levels |
| --- | --- |
| 11516 | low |
| 11906 through 11913 | 00010111 |
| 11579 plus each of the 31 [probe offsets](penta_toll_swift_boot_sync.py) | high |

[Sync.dates](../../../Rule30/PentaTollSwiftBootSoloSyncDate.lean) proves
that exactly the starts of turns pass. The eight consecutive bits
isolate one of 101 possible phases in the stock region. The low
sample rejects later copies of this phase. If the stock region
starts 101 to 17753 ticks later than expected, one of the mandatory
high samples lands in its preceding dark interval. Smaller shifts
are ruled out by the eight-bit comparison. This covers initial
time and all intervening ticks without any assumption about the
unprotected intervals.

## Zero tests

On the [decrement station](../grow/README.md) take q = b = 0.
[Sync.countdown](../../../Rule30/PentaTollSwiftBootSoloSyncZero.lean)
shows that under the finite countdown test the first match is
exactly 69537 times ((X+1)(X+2)/2 − 1). The same test is obtained
with the clock and one high at site 3 at relative time 348.

For the [transfer station](../transfer/README.md), look
for two matches separated by P ticks. Equivalently use the forty
clock samples and high readings at site 3 at offsets 348 and
69885. `Sync.move` gives the exact first pair start on a finite
successful transfer and `Sync.episode` gives arbitrarily late
pairs with growing gaps if the infinite ordered return holds.
These conclusions concern a fixed pair of times relative to each
candidate start. The observer can announce a positive result after
the second comparison, regardless of when listening began.

## Replay

Build `orbit_fast` and `preload_fast` and run

```sh
python3 -B -m research penta_toll_swift_boot_sync 1 225 226 227
python3 -B -m research penta_toll_swift_boot_sync 0 221 222 226 229 --turns 2
```

The first run checks all 208611 candidate starts and finds one
zero at tick 139074. The second checks 139074 starts and finds
zeros at 0 and 69537. The replay checks the clock at **every**
tick, then the full spatial pattern and site-3 contact at each
clock hit. Lean supplies the implication from a pattern match
to a clock hit at all other times.
