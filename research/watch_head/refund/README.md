# A freed slot controls the next scan

One finite Rule 30 seed repeatedly allocates and frees storage. **The
very next allocation reads a bit written by the release of slot one.**
For any released slot, its next visit reads the freed value on the
same ray. All higher occupancy bits survive from the release through
that reallocation. Every positive slot is allocated and freed infinitely
often, on a clock of exactly 46 ordinary ticks per operation.

This uses the [Slots](../slots/README.md) pulse train with a different
logical interpretation. It has a fixed arithmetic schedule. Across two
operations the occupancy word advances by two, so this is still a
single counter with a structured intermediate state. It provides no
general command to free an arbitrary record or run a chosen program.

## Follow a release

```sh
make orbit_fast
python3 -m research watch_head_refund 0 --payload 1
python3 -m research watch_head_refund 0 --payload 0
python3 -m unittest discover -s tests -p test_watch_head_refund.py
lake build Rule30.WatchHeadRefundPair
```

Ray i is physical site i+t at tick t. The first example begins with
slots zero and one occupied. Slot zero stays reserved permanently.

| Tick | U,V | Occupied slots | Observation |
| ---: | --- | --- | --- |
| 0 | 0,0 | 0,1 | Allocate slot two |
| 46 | 1,0 | 0,1,2 | Start the release of slot one. B on ray 26 is zero |
| 50 | | | B receives one at site 76 |
| 92 | 0,0 | 0,2 | Slot one is free. The next allocation selects it |
| 138 | 1,0 | 0,1,2 | B is one at the next allocation scan |
| 141 | | | That scan reads one at site 167 and stops |
| 142 | | | B receives zero at site 168 |
| 184 | 1,1 | 0,1,2 | Begin allocation of slot three |

The raw polarity is one for free at a reached slot. The first and last
physical writes in the table refer to the **same record**. The equality
between the write and the next read concerns endpoints. B can change
in between.

A separate intervention replaces just the one at tick 50 by zero. At
tick 141 the scan sees zero and continues. It reaches slot two. In this
example it stops there. More generally the changed scan reads one at
slot two exactly if two was the original allocation. The proof makes
no assumption about decoded amounts in the altered future.

## What acts physically

At every 46-tick handoff, let Z, A, B and C be the raw bits on rays
27, 25, 26 and 24. Z tests equality of the amounts. The next block
applies these laws for arbitrary settings of those four cells and
arbitrary lower rays.

```text
Z' = NOT Z
A' = A XOR Z
B' = B XOR (NOT Z)
C' = C XOR B XOR (A AND NOT Z)
```

At equality, A changes while B keeps its value. The written A is one
exactly when the allocation address is one. In the next block B changes,
A is retained and both feed C. Replacing A alone at that handoff
reverses C at the next one. Changing the physical release write to
B affects both the next scan and its A and C cells. Neither experiment
is needed on the unedited orbit.

The scan is the first departure from a left-moving pair `01`. Its
slot rays are the fixed [carry taps](../contact/README.md) of the
reference pulse train, starting at 27, 26, 24 and 23. A launch reaches
every occupied low slot through the least free one. At that slot it
stops. All reached nonzero slots receive the complement of their final
occupancy bit for the completed allocation and release.

The observer follows moving rays, decodes a row and interprets the
control values. It never sets an address, time interval or bit during
evolution. The physical flag and scratch updates are local. The full
numeric fee is decoded from the row. A distant scan can still be under
way when a later handoff occurs. No claim is made that its result has
traveled back to the flag.

## Which amount changes

Let X be the occupancy bitmap and j the least free index. Define
`fee(1) = 1` and `fee(j) = 2^(j−2)` for j ≥ 2.

| Control | Action | Occupancy after 46 ticks |
| --- | --- | --- |
| Z = 1 | Add fee(j) to U, keep V | Occupy j, keep every other slot |
| Z = 0 and A = 1 | Add one to V, keep U | Keep all slots |
| Z = 0 and A = 0 | Subtract the previous fee from U, keep V | Free slots 1 through j−1 |

With initial amounts b,b, take any higher payload h and the two
arguments `--payload 4h` and `--payload 4h+1` evaluated as integers.
The two initial bitmaps differ only at slot one. Both charge exactly
one and hence reach b+1,b at tick 46. The first has written A = 1
and the second A = 0. At tick 92 the first has b+1,b+1, the second
b,b. Their initial higher payload remains unchanged.

## Reuse and the invariant

The phase E increases by one every 46 ticks. Let d be the index of
its lowest one. Then

```text
X = E + 2^d − 1
U = floor((X+1)/4) + fixed adjustment
V = U − fee(d)                    with fee(0) = 0
```

At equality d = 0. After two blocks X has increased by two. At the
intermediate step d = j. If j is greater than one, the refund clears
exactly the positive slots below j. The higher data at indices above
j can be arbitrary.

When slot i is freed, its next visit is exactly `46 × 2^i` ticks after
the release launch. No intervening scan reaches i. At this next launch
i is the least free slot. Its one is read and it receives zero again.
Every handoff after the refund, through this allocation, keeps all
positions above i. All positions above j are protected from the start
of the original allocation. The same proof applies at arbitrarily
large i. Arbitrarily large positive charges and refunds occur even
after both amounts have exceeded any given bound.

The input uses the [Slots encoding](../slots/README.md) with arbitrary
b, d and high payload h. It starts with U = b + fee(d), V = b and
`X = 2^(d+1)(h+1)−1`. Double the signed adjustment tag from Slots.
The initial phase is `E = X+1−2^d`. The same fixed blank left and
372-cell right backgrounds work for all inputs. A bounded spatial
window suffices to recover E, d, X, U and V. The input patch can have
exponential length in d.

## Verification

Import `Rule30.WatchHeadRefundPair`. The namespace is `Rule30.HeadRefund`.

* [Arithmetic](../../../Rule30/WatchHeadRefund.lean) and
  [release](../../../Rule30/WatchHeadRefundTurn.lean) prove charging and the
  exact bits freed. [Machine.step, forever, lap, parsed](../../../Rule30/WatchHeadRefundRun.lean)
  and [Machine.update, changed](../../../Rule30/WatchHeadRefundChoice.lean)
  give the state decoder, immutable cadence and two physical choices.
* [Machine.scan](../../../Rule30/WatchHeadRefundScan.lean),
  [Valid.protected, retained](../../../Rule30/WatchHeadRefundGuard.lean) and
  [Machine.reuse, immediate](../../../Rule30/WatchHeadRefundReuse.lean) cover
  the full interval between release and reuse.
* [Machine.redirect, early](../../../Rule30/WatchHeadRefundEdit.lean) and
  [Machine.contrast](../../../Rule30/WatchHeadRefundLocal.lean) isolate the
  influence of the release. [Machine.recurs, churn, large](../../../Rule30/WatchHeadRefundGrowth.lean)
  establish unbounded recurrence. [separate, choices](../../../Rule30/WatchHeadRefundPair.lean)
  establish the paired ordinary executions.

The [replay](watch_head_refund.py) checks the physical observations and
complete decoded windows on a single light cone. AVX-512 runs covered
96 combinations of b, d and h plus 45 edited comparisons. A longer
run checked 515 handoffs through tick 23,644. The
[tests](../../../tests/python/watch_head/test_watch_head_refund.py) also compare a Python light
cone and the native runner. The infinite statements come from Lean.
