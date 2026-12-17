# Complete continuations after either generated bit changes

On [Surf](../surf/README.md), toggle either, both or neither of
the first two generated heads. The same cyclic program continues
from the changed pair. Every subsequent live command has a correct
physical head and write mask. In each program one of the four
choices gives an unbounded growing tape with full payload readback.
Each other choice drains.

The [stationary detector](../../../Rule30/QueueVetoSailResult.lean) sees
**101001 at site 6** exactly on the drains. Only the unedited
paths are ordinary computation. The others are diagnostic copies
with one or two external cell changes.

## Outcomes

Each table entry gives the first end tick of 101001. A dash means
the exact 22-tick oscillator continues forever. The payload can be
any finite binary word.

| Controls | Neither | B only | A only | Both |
|---|---:|---:|---:|---:|
| 00 | 244 | — | 332 | 332 |
| 01 | — | 420 | 354 | 354 |
| 10 | 200 | 200 | 222 | — |
| 11 | 354 | 354 | — | 200 |

Call the two resulting head values p and q. A is encountered at
tick 17, site 53. For p = 0 the next head is at tick 33, site 68.
For p = 1 the extra zero written at A moves B to tick 65, site 100.

The tape at B therefore consists of q followed by p zeroes. Its
first empty appointment occurs at tick 49 for 00, 129 for 10 and
321 for 11. Every ordinary alarm follows the empty appointment.
There is one timing exception among the diagnostics. On program
10 with B toggled, the alarm ends at 200 and the altered tape empties
at 321. The alarm predicts eventual exhaustion on this trajectory.

## How the interpretation survives an edit

The parser follows the same compact update throughout, including
the original cyclic table on all subsequent laps. Reuse the opening
rank addresses and the original eastern bank. At B the parser may
[recompute](../../../Rule30/QueueVetoSailRanks.lean) addresses projected
strictly west of 36 by applying the dyadic rank search to the row
just after B. Those ranks are unused at that point. On an ordinary
trajectory every address agrees with the old one.

The [proof of clock alignment](../../../Rule30/QueueVetoSailClock.lean)
extends each new clock back to the common time origin using its
known period. [Every sample](../../../Rule30/QueueVetoSailWalk.lean) the
actual parser takes from that clock is after the second contact.
The extension is a mathematical device. The moving parser still
uses external rank and timing calculations, while the stationary
alarm requires only six consecutive observations of site 6.

For p,q = 0,1 the queue grows to at least `(n+8)/11` symbols after
n further commands from B. The [payload bank](../../../Rule30/QueueVetoSailPayload.lean)
retains all its original addresses. Each raw bit agrees at tick one,
its write-side sample and its later head sample. These claims also
apply when a change rescues a program that would otherwise drain.

This result concerns the two generated controls. It does not extend
the full continuation proof to a change deep in the loaded payload.
The receiver still cannot hear arbitrarily late choices.

## Checks

```sh
make orbit_fast
python3 -m research queue_veto_sail
python3 -m unittest discover -s tests -p test_queue_veto_sail.py
lake build Rule30.QueueVetoSailResult
```

For each of two one-bit payloads the native replay checks all sixteen
paths. It covers every moving sample up to exhaustion or the first
payload head, plus the stationary trace through tick 600. All eight
survivors read the data at tick 1,105,921 for zero and 1,101,825 for
one. The all-time and arbitrary-width claims rely on Lean.
