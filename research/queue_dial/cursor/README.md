# Two moving cursors for the Penta queue

[Cursor](../../../Rule30/QueueDialCursorResult.lean) follows the same literal
Rule 30 orbit as [Gong](../gong/README.md). Both cursor locations
come from actual observations starting at tick one. **No table of
taps, command rank, elapsed clock or queue length is needed to follow
the binary commands.** A finite program counter selects the next
of the five Penta appendants. Coincident cursors mean empty.

The decision and deletion use the tick-one template alone. Each write
uses an additional reference to the row at the start of that write.

**The reader remains external.** The cursors move in an unbounded
coordinate system. A comparison or a scan can inspect arbitrarily
many cells. During a write the old row must remain available west of
the old rear, as far as the first mismatch. The strip can contain the
tape. Selecting Penta report indices also remains external. This gives
no fixed local signal or autonomous controller inside Rule 30.

## Operations

Use right-moving coordinates, so coordinate i at tick t refers to
ordinary site i+t. Start at the tick-one row. Its template is fixed
by the [literal patch](../bearing/README.md) between periodic tails.
The eastern endpoint is the final sentinel.

* **Scan** west from the endpoint to the first mismatch with the
  reference. Return its coordinate.
* **Wait** at a cursor until the first strictly later tick at which
  the whole interval from that cursor through the endpoint matches
  the reference, including both endpoints.

[Start](../../../Rule30/QueueDialCursorPrime.lean) by advancing one tick and
scanning against the template. For each input and encoded program
bit, wait once at the position just found and scan again. Wait twice
at the final position. Put both cursors there, then append the input.

### Read and delete

1. Wait four times at the front cursor. Scan against the template
   to get coordinate A.
2. Wait twice more at the same cursor. Scan to get B.
3. The bit is **one exactly when A is west of B**. Take the western
   of A and B as the new front. Wait there once to finish deletion.
4. If the bit was one, append the current rule. Rotate the program.

Both scans find their answer between the cursors. The positions are
always distinct. The reader never needs the physical distances in
advance.

### Append one bit

Save a reference to the current row. Wait four times at the rear
using this reference. Scan against it to find the next rear. For
a one, wait twice more at the **old** rear using the same reference.
Move the rear to the position just found. Repeat for subsequent bits.

## Why the order carries the decision

For the proof only, let T(k) be the rightmost change after 2^k
ticks relative to tick one. These positions move strictly west as
k increases. From any point on the orbit an interval beginning at
T(k) returns to itself for the first time after 2^(k+1) ticks.
[Scan](../../../Rule30/QueueDialCursorScan.lean) and
[Return](../../../Rule30/QueueDialCursorReturn.lean) justify the inclusive
boundary, including the intervening ordinary ticks.

At a command with front T(j), write H = 2^(j+1). For a head b and
remaining tape v the release age since tick one is

```
H (6 + 2b + 8 body(v)).
```

Each front wait lasts H ticks. The two scans inspect the following
normalized ages after subtracting the common multiple 8 body(v).

| Head | After four | After six | A | B |
|---|---:|---:|---|---|
| 0 | 10 | 12 | T(j+2) | T(j+3) |
| 1 | 12 | 14 | T(j+3) | T(j+2) |

The rightmost difference is determined by the largest power of two
dividing each age. Thus [both orders](../../../Rule30/QueueDialCursorOrder.lean)
give T(j+3) as the new front. Its next [template return](../../../Rule30/QueueDialCursorPop.lean)
is the normalized age 16, exactly the release of the tail.

Likewise, four [rear waits](../../../Rule30/QueueDialCursorRear.lean) at T(d)
take 2^(d+3) ticks, exposing T(d+3) in the comparison with the
saved row. Four or six waits add the intended octal digit 4 or 6.
The two cursors therefore stay three ranks apart per occupied bit.

[Path](../../../Rule30/QueueDialCursorPath.lean) proves a unique trajectory.
The source terminates if and only if some designated Penta read is
high. On termination every sufficiently late report is high. The
result tolerates arbitrary cofinal report losses while the reader
continues to process intervening commands.

## Independent checks

```sh
lake build Rule30.QueueDialCursorResult
python3 -m research queue_dial_cursor
python3 -m unittest discover -s tests -p test_queue_dial_cursor.py
```

The replay doubles a finite viewport if a scan would run off its
western end. It compares the full physical history with the native
runner after recording the decisions. On input `1` with appendant
`1`, the first two scan pairs are (−8, −4) and (−15, −12), both high.
With appendant `0`, the second pair is (−20, −22), giving a generated
low. These are finite checks. The general statements are in Lean.
