# A first-free scan with an unbounded recurring countdown

On one Rule 30 orbit, an equality test selects which of two amounts
grows. When U equals V, the machine finds the least unused address j,
marks it occupied and adds j to U. While V is smaller it increases V
by one at a time. Both amounts then agree again.

**Every allocation reads the bit written by the preceding allocation.**
That bit permits the physical scan to go farther. The count left to
complete can be arbitrarily large on a single finite input. All other
occupancy bits, including arbitrary reservations beyond the chosen
address, keep their meaning.

This is a restricted use of unbounded storage. Slots can be occupied
but cannot be freed. A moving observer recognizes visits of variable
duration. The amounts and occupancy map share a single increasing
phase and a fixed adjustment. The computation has no programmable
branch to a different memory algorithm or stationary halting test.

## A changed record affects the second charge

```sh
make orbit_fast
python3 -m research watch_head_slots 0 0 --steps 10
python3 -m research watch_head_slots 0 0 --payload 2 --steps 10
python3 -m unittest discover -s tests -p test_watch_head_slots.py
lake build Rule30.WatchHeadSlotsFork
```

Slot zero is reserved. The second input also reserves slot two. Here
X is the occupancy bitmap, printed most significant bit first.

| Tick | First U,V | Second U,V | First X | Second X | Operation starting here |
| ---: | --- | --- | --- | --- | --- |
| 0 | 0,0 | 0,0 | 1 | 101 | Allocate 1 |
| 46 | 1,0 | 1,0 | 11 | 111 | Count |
| 92 | 1,1 | 1,1 | 11 | 111 | Allocate 2 or 3 |
| 138 | 3,1 | 4,1 | 111 | 1111 | Count |
| 230 | 3,2 | — | 111 | — | First orbit counts again |
| 276 | 3,3 | — | 111 | — | First orbit allocates 3 |
| 322 | 6,3 | 4,2 | 1111 | 1111 | Both count |

Ray i is site i+t at tick t. In both cases ray 26 receives a zero
at tick 50, site 76. At the second allocation it supplies that zero
at tick 141. The scan proceeds to ray 24. The first run finds a free
slot there, the second continues to ray 23. Ray 24 differs between
the two ordinary orbits at every tick. Every ray from 25 through
371 agrees at every tick.

A separate experiment changes only site 76 at tick 50 from zero to
one in the first run. The next allocation now stops back at ray 26.
No edited future is assumed to be a valid encoding. The general
proof of this dependence applies at every allocation, at unbounded
distances.

## Encoding and logical transitions

Choose arbitrary U ≥ V ≥ 0 and an arbitrary finite natural number h
of higher reservation bits. Write d = U − V. Initialize

```text
X = 2^(d+1) (h+1) − 1
E = X + 1 − 2^d
```

The low d+1 bits of X are ones. Define price(X) as the sum of all
set bit indices. Keep the fixed signed adjustment U − price(X) in a
separate [hidden bank](../../quad/hidden/README.md). Its magnitude is stored twice
in the index n, with one added if the adjustment is negative. The
current amounts satisfy

```text
U = price(X) + adjustment
V = U − d
```

| Test | Change | Ordinary ticks |
| --- | --- | ---: |
| d = 0 | Allocate j, the first zero bit of X. Raise U by j and leave V alone. | 46 |
| d > 0 | Raise V by one and leave U and X alone. | 46 × 2^(d−1) |

During the first operation E increases by one. Its new lowest set
bit is j, so the new difference is j. The second operation sets
phase bit d−1. The difference drops to d−1. In both cases d is
exactly the index of the lowest set bit of the current E. The charge
and its j count steps take 46 × 2^j ticks in total. The next free
address is strictly larger, establishing the unbounded return.

## One physical row

Prepare a reference row of zeros below site 33. From site 33 upward
use the hidden bank in its ordinary coordinates, with blocks 0 and
n+3 marked and all other blocks unmarked. Run 46E ticks and translate
the result back 46E sites to obtain the initial state. This is a
finite effective construction with potentially exponential cost in
the address. Both backgrounds are fixed for all inputs, blank on
the left and a 372-cell word on the right.

At a visit r ticks after initialization, the leftmost one lies at
`r + 33 − 92E`. The upper bank has moved r sites to the right. The
same two mark searches as in [Equity](../equity/README.md) recover
r and n on a single row. The left edge then supplies E. Its lowest
set bit gives d, and `X = E + 2^d − 1` gives the entire map. This
finite-window decoder needs neither a visit count nor the initial
amounts. A separate tap decoder reads E to any requested precision.

## Physical control and restoration

At every visit read Z,A,B,C on rays 27,25,26,24. Z indicates
equality. During the first 46 ticks exactly one of A and B changes,
with the following equations valid for arbitrary settings of the
four bits at the interface.

```text
Z' = NOT Z
A' = A XOR Z
B' = B XOR (NOT Z)
C' = C XOR B XOR (A AND NOT Z)
```

On an ordinary run A XOR B equals Z. At equality the written A'
equals the retained B and indicates whether j = 1. During the next
46 ticks the pair acts on C. Replacing just A' at the handoff
complements C at tick 92 and preserves B and Z there. The records
A,B are scratch cells and longer visits include further blocks.

The [moving scan](../contact/README.md) begins on ray 33. Its
first departure from the two-cell pattern `01` locates the first
one below the source. The slot rays are `33 − D(i)` where D(i)
is this first-one distance on the reference orbit at tick
`46 × 2^i`. The first distances are 6, 7, 9, 10, 13, 14 and 16.
These addresses are independent of the adjustment.

* At a positive gap d, the scan reaches slot d−1, reads zero and
  writes one. The next visit reads this one and stops there.
* At equality the flag is rewritten to zero. The launch 46 ticks
  later sees that zero and proceeds through every occupied slot
  below j, stopping at j. At every reached slot it reads the
  complement of the previous occupancy bit and writes the bit itself.
* Lower slots temporarily hold ones. Countdown scans stop at
  j−1, j−2, …, 0, reading one and writing zero at each of these
  rays. The next allocation scan sees the restored zeros. At j it
  also sees the new zero from the preceding allocation and goes on.

The logical update at 46 ticks is a decoded state. The literal remote
write happens during the scan launched there. Scans can overlap.
Equality of a written bit and the next read refers to the endpoints.
The bit can change in between.

## Proof and replay

All theorems are in `Rule30.HeadSlots`.

* [Bitmap](../../../Rule30/WatchHeadSlots.lean), [price](../../../Rule30/WatchHeadSlotsPrice.lean)
  and [state](../../../Rule30/WatchHeadSlotsState.lean) prove the arithmetic.
* [Engine.step, Engine.run, exteriors](../../../Rule30/WatchHeadSlotsMachine.lean)
  and [Engine.parsed](../../../Rule30/WatchHeadSlotsDecode.lean) establish the
  full row and decoder. [Engine.update, cycle, large](../../../Rule30/WatchHeadSlotsCycle.lean)
  prove the two transitions and recurrent unbounded gap.
* [block](../../../Rule30/WatchHeadSlotsGate.lean) and
  [Engine.act, choice](../../../Rule30/WatchHeadSlotsRead.lean) prove the gate.
  [Engine.pass, lookup](../../../Rule30/WatchHeadSlotsScan.lean) and
  [Engine.back, reuse](../../../Rule30/WatchHeadSlotsReturn.lean) establish
  the literal writes, countdown and repeated use.
* [Engine.redirect, switch, reply](../../../Rule30/WatchHeadSlotsEdit.lean)
  cover the single-cell experiments. [isolated, taps, compare](../../../Rule30/WatchHeadSlotsPair.lean)
  and [reserveBit, ordinary, fork](../../../Rule30/WatchHeadSlotsFork.lean)
  give the pair of ordinary inputs for arbitrary initial reservations.

The [replay](watch_head_slots.py) observes exact light cones. AVX-512
runs checked 80 inputs with all `0 ≤ V ≤ U ≤ 3` and `0 ≤ h < 8`,
plus 96 separate interventions. Starting at 0,0 with no extra
reservations, a longer run checked 78 visits through the twelfth
allocation, ending its measurements at tick 188,416. The
[tests](../../../tests/python/watch_head/test_watch_head_slots.py) also cover all 16 independent
scratch settings. These finite runs supplement the Lean proofs.
