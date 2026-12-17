# A continuous first-return reader for Penta

[Gong](../../../Rule30/QueueDialGongResult.lean) starts at tick one of the
[Bearing row](../bearing/README.md) and follows every binary command
of the live Penta queue. It selects each next observation by comparing
moving strips on **every ordinary tick**. It needs no outside signal
announcing a command opening and never branches on elapsed time.
This improves on the [Portico](../portico/README.md) opening
requirement.

**An unbounded external reader remains.** It uses calibrated moving
sites, the command number, the occupied length, a growing spatial
reference and the fixed Penta report calendar. A self-return uses a
snapshot of the current strip. That snapshot can carry the tape.
The proof supplies neither an internal selector nor a fixed local
halting alarm.

## How to follow the orbit

Use moving coordinates, where site i at time t is physical cell i+t.
The reference row is the row at tick one in these coordinates.
For rank j, its tap is the rightmost difference between this row
and its successor after 2^j ticks. The strip of rank j runs **strictly
east of the tap** through the last header sentinel. The starting rank
r is one plus the combined length of input and encoded program.

A return always waits at least one tick. A template return compares
with the tick-one strip. A self-return compares with the strip saved
when the wait began.

1. Wait for the first template return at rank r+1. Process the input
   by the append rule below starting at rank r.
2. At binary command n with occupied length m, put j = r+3n. Read
   the tap of rank j+1. Equality with its tick-one value means high.
   On a high select the current appendant. On a low select nothing.
3. Wait for the first template return at rank j+4. This deletes the
   previous head. Process the selected appendant starting at rank
   j+3m. Update the length to m−1 plus the appendant length. Advance
   to the next command.

For each bit appended at rank d, wait for the first self-return at
rank d+2. For a one, save a fresh strip and wait for the first
self-return at d+1 as well. Advance d by three per bit.

These operations choose observations only. Rule 30 runs continuously
from the literal input patch. [Physical](../../../Rule30/QueueDialGongPhysical.lean)
identifies the physical rows and proves that the program header can
be recovered at every release.

## Why these are the right events

The proof uses the following age since tick one, with the head at
the least significant end.

```
body([]) = 0
body(b :: v) = 4 + 2b + 8 body(v)
release(j,w) = 2^j (body(w) + 2)
```

At release of b :: v, dividing the age by 2^(j+1) gives
3+b+4 body(v). The next tap toggles with the parity of that quotient.
The release of v at rank j+3 is a multiple of 2^(j+4), and the gap is
only 2^j (10−2b). It is exactly the
[first subsequent template return](../../../Rule30/QueueDialGongPop.lean)
at that rank. Each [append](../../../Rule30/QueueDialGongWrite.lean) increases
the age by 2^d (4+2b), exactly the sum of the specified self-return
periods. The reader never computes those durations to choose an event.
The age itself still encodes the queue, so an arithmetic observer could
reproduce this schedule.

[Path](../../../Rule30/QueueDialGongPath.lean) proves uniqueness for every
live command, including the occupied length. The source terminates if and only if at least one
designated Penta read is high. Terminating runs eventually read high
at every such index. Any cofinal subset of report indices suffices if every
intervening binary command is still processed.

## Checks

As a [diagnostic](../../../Rule30/QueueDialGongVeto.lean), when the current
command appends nothing and a second bit remains, toggle the next
tap at the current command. This preserves the current decision and
every subsequent strip comparison up to the next release, yet
reverses the next live bit. This intervention is absent from ordinary
execution.

```sh
lake build Rule30.QueueDialGongResult
python3 -m research queue_dial_gong
python3 -m unittest discover -s tests -p test_queue_dial_gong.py
```

The finite replay compares every intermediate moving strip from tick
one with the native runner. On input `1` with sole appendant `1`,
the first three releases occur at ticks 129, 1,025 and 8,193. Replacing
the appendant with `0` gives a generated low at 769. Appendant `10`
gives the second release at 40,961. These are small examples. The
unbounded Penta statement is proved in Lean.
