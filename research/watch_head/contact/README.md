# Physical carry scans on growing memory

A single high cell on a blank Rule 30 line suffices. At every positive
tick a left-moving pair starts a scan. It crosses a run of zeros, reaches
the first 1 and rewrites all addressed bits it passed, including that
last one. The bits lie on right-moving rays, so a later scan can read
exactly what the earlier crossing wrote. The accessed distances have
no finite upper bound.

This also works for every program in the four-bit reversible library.
For example, on the counter program the pulse reaches the same storage
rays that the numerical decoder uses for the high part of Y.

## What counts as a scan

Take the launch row as time 0. A 1 is present at site s. The pair at time
t occupies sites s−t−1 and s−t in increasing order. The usual code is
`01`. A right 0 signals a hit at distance 2t. Otherwise a left 1 signals
a hit at distance 2t+1. At launch only the left test is new.

For any k > 0, assume just that the k−1 sites between s and s−k are
zero. Write a for the old bit at s−k. Its storage ray occupies
s−k+t at time t. The following are exact identities.

| Distance | Physical test | Test cell | Write on that ray |
|---|---|---|---|
| k = 2t | right cell at tick t | 1−a | 1−a at tick t |
| k = 2t+1 | left cell at tick t | a | 1−a at tick t+1 |

The right test has priority when the two cells change together. At odd
distance the right cell is 1, which forces the complement at the next
tick. Both claims allow arbitrary data on either side of the interval.
They follow by shrinking the blank interval in a Rule 30 light cone.

The scanner is a pattern in the ordinary spacetime diagram. The first
departure from `01` is the end of its specified operation. Rule 30 keeps
evolving beyond that event. No external write, stop command or restart
is used.

## Returning to the same address

Choose any seed whose first 1 is at s. Suppose the suffix from s rightward
returns after P > 0 ticks, shifted P sites right. Write D(i) for the
distance to the nearest 1 strictly to the left of the returned source at
tick P·2^i. Distances use the moving frame. Thus the addressed ray has
initial coordinate s−D(i).

* D(i) is strictly increasing and i < D(i) < 2P·2^i.
* Replace the initial bit at this address by either value and choose
  **every cell farther left freely**. The scan still reaches that bit.
* After P·2^i ticks every site strictly to the right of this ray returns,
  and the addressed ray holds its complement. This repeats forever.
* The value at the crossing is the literal input of the next probe at
  this address. For either value and every choice of the deeper cells,
  the endpoints agree. The ray can change in between. On the single-cell
  orbit, launch 8 writes 0 to ray −6 at tick 11. That ray reads 1 at
  tick 12 and returns to 0 at tick 16.
* The deeper raw bits generally change. The update is invertible at
  each finite precision. For example, a prefix of w bits starting on
  the addressed ray returns after 2^w such periods.

The exact recurring suffix and complement distinguish this operation
from comparing two externally prepared histories. An additional Lean
dependency theorem allows either value as an independent input at the
crossing. The deliberate flip in the Python test checks only that
dependency.

## Nested carries on one orbit

Use the original seed without any replacements. Count launches at
multiples of P. Encode the logical integer n by the complete row at
launch n+1 in the moving frame. This is an effective finite patch for
the single-cell seed. One period implements increment. The decoder
takes the current row and any requested precision w, and returns
n modulo 2^w without using a clock.

Suppose n+1 = 2^i·(2m+1). The scan traverses exactly the addresses
0 through i and stops at i. These are precisely the trailing 1 digits of
n followed by its first 0. At every visited address the old raw bit is
the complement of the old logical digit. The crossing writes the
complement of the new logical digit. The whole quotient above bit i
is m before and after the increment.

A visit to address j at launch L is followed by its next visit at
L+2^j. No intervening launch reaches j. The write has happened by
that next launch. Shorter scans may overlap a longer scan, so a
logical period need not include the finish of its entire scan.

For the single high cell, the first ten distances are
1, 3, 4, 6, 7, 9, 15, 16, 24 and 25. At launch 8 the logical count
changes from 7 to 8.

| Address | Ray | Test tick and site | Write tick and site | Raw change |
|---|---|---|---|---|
| 0 | −1 | (8, 7) | (9, 8) | 0 → 1 |
| 1 | −3 | (9, 6) | (10, 7) | 0 → 1 |
| 2 | −4 | (10, 6) | (10, 6) | 0 → 1 |
| 3 | −6 | (11, 5) | (11, 5) | 1 → 0 |

## Four-bit programs and the moving alarm

The program cells return after 16 rounds of 512 ticks. The leftmost
high cell of the initial controller is at site 0, 1 or 2. Using that
source and P = 8192 yields exactly the independently defined
`Memory.ray` addresses in every program.

For the counter program `0x4111`, initialize X = 1 and Y = 4n.
The first two-cell scan starts at s = 2. At n = 0 it remains `01` forever.
For n > 0 it always departs from `01`, with unbounded first-hit delays.
This is a moving alarm for a **nonzero** high count at that phase.
Silence at a finite time cannot certify zero.

## Scope

These scans perform a fixed increment. The launch source moves at the
maximum speed to the right, so contacts farther left cannot steer that
source. The result gives literal local read, rewrite and reuse at
unboundedly many addresses and an invariant for all other logical
digits. Programmable selection among different unbounded memory
operations and an exact general halting test remain open.

## Verification

Import `Rule30.WatchHeadFour` for the entire construction. The main
proofs live in the following modules.

| Module | Main results |
|---|---|
| [WatchHeadContact](../../../Rule30/WatchHeadContact.lean) | `Clear.read`, `Clear.complement`, `Stops.contact` |
| [WatchHeadClock](../../../Rule30/WatchHeadClock.lean) | `Train.bounds`, `Train.decode`, `Train.all_launches` |
| [WatchHeadReturn](../../../Rule30/WatchHeadReturn.lean) | `Armed.cycle`, `Armed.forever`, `Armed.transfer`, `Armed.recover` |
| [WatchHeadCarry](../../../Rule30/WatchHeadCarry.lean) | `Train.reuse`, `Train.visit`, `Train.ripple`, `single.finite` |
| [WatchHeadAlarm](../../../Rule30/WatchHeadAlarm.lean) | `Train.nonzero`, `Train.unbounded` |
| [WatchHeadFour](../../../Rule30/WatchHeadFour.lean) | `Memory.train.sameRay`, `Memory.read_write`, `Counter.tap_visit`, `Counter.nonzero` |

The Python replay independently predicts the distances on a clipped
strip and samples the full physical orbit with the native runner.
On AVX-512 the single cell passed 16,384 launches with 32,767 visits.
The counter passed 64 launches with 127 visits through tick 524,296.
These are finite checks of the general Lean theorems.

```bash
python3 -m research watch_head_contact --launches 16
python3 -m research watch_head_contact --four 0x4111 --launches 8
python3 -m unittest discover -s tests -p 'test_watch_head_contact.py'
```
