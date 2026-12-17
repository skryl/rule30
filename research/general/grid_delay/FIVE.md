# Five adjacent ones give repeated conditional writes

Start ordinary Rule 30 with five ones at sites −1 through 3 and zeros
everywhere else. The initial row contains no program, clock track or
record of future answers. A four-bit controller runs forever. A value
written halfway through one operation is used a tick later, and the
final value controls another write in the next operation.

The four bits are also the first four entries of a sequence of physical
cells with no last entry. Every assignment to any finite prefix recurs
on that very same orbit. The time to see all assignments grows
exponentially.

For a second register on this same orbit, see [the serial arithmetic
gate](SERIAL.md). Its intermediate result controls three later
writes. The [work tape](TAPE.md) accepts independent input bits and
uses the same controller. [Where the next operation happens](GAPS.md) follows the
changing addresses and shows how a periodic strip forms and clears.

## Finding the controller

At tick `t`, read the three sites `t−1, t, t+1`. They are all high
exactly when a new operation begins. This happens every eight ticks,
including tick zero. The reader can recognize the next operation from
the pattern alone. The reader moves one site east each tick.

Write `x(r)` for the bit at site `t+r`. A fixed offset `r` in this
moving frame is called a ray. A tick changes each bit by

```
x'(r) = x(r) XOR (x(r+1) OR x(r+2)).
```

At the three-high marker read four bits A, B, D, E on rays −3, −4,
−12, −13. Their values at the next marker are

```
A' = NOT A
B' = B XOR A
D' = D XOR NOT (A AND B)
E' = E XOR NOT (D AND (A OR B)).
```

The first four readings are `0000`, `1011`, `0101`, `1110`.
All sixteen states appear before the first return to `0000`.
[Five.update and Five.raw_marker](../../../Rule30/GridDelayFive.lean)
prove the step and the marker. The proof checks the seventeen cells
from −13 through 3 in each controller state. Cells below −13 may
contain any tape. The formula for a tick keeps that tape from changing
the controller.

## Which value controls the next write?

[Five.first, Five.chain and Five.autonomous](../../../Rule30/GridDelayFiveAct.lean)
identify several successive uses of the same physical register.
Measure offsets in time from any marker.

| Ticks later | What has happened |
| --- | --- |
| 1 | Ray −7 holds `A AND NOT B`. |
| 4 | Ray −12 now holds `U = D XOR (A AND NOT B)`. Rays −11 and −10 hold 0 and A. |
| 5 | Ray −13 has just been toggled by U. |
| 8 | Ray −12 holds `U XOR NOT A`, exactly the new register D′. |
| 16 | Ray −13 holds `E′ XOR NOT (D′ AND (A′ OR B′))`. |

These statements all describe the unedited run. To distinguish a
causal input from a correlated reading, `choose` also proves what
would happen on a copy with arbitrary values placed at rays −12 and
−10 four ticks in. The new −12 bit still drives −13, and both values
determine D′. Similarly, `feedback` changes just the registered D′ and
proves its effect at the next marker. The effect is masked when A′
and B′ are both zero.

## Storage beyond the controller

Compare the initial row with the row after `8 × 2^j` ticks in the
moving frame. Let `tap j` be the greatest offset where the two rows
differ. This is a finite computation for each j. The first twelve
offsets from the replay are

```
−3, −4, −12, −13, −16, −20, −22, −23, −25, −29, −30, −32.
```

[Five.positions and Five.depth](../../../Rule30/GridDelayFiveExtension.lean)
prove the first four addresses and bounds for all j. In particular
`tap j ≤ −3−j`. The key fact from
[Transit.Front.Rays](../../../Rule30/TransitFrontRays.lean) is that
the rightmost difference survives every tick. Doubling the waiting
time cancels this difference and shifts the rightmost change farther
west. A fresh raw bit then doubles the number of possible readings.

For any four controller bits and any prescribed n further bits,
`Five.every` gives some `q < 2^(n+4)` for which the entire assignment
is present at each marker numbered `q + 2^(n+4) × m`. The next
controller operation still obeys the same law. No choice of the
initial row depends on n, the assignment or m.

## A carry visible in the current row

At a marker, look immediately west of the three highs. Skip zeros
until the first high. Except at the initial marker, this always finds
a cell. If the marker number is `2^j × (2m+1)`, that first high is
exactly at `tap j`. [Five.active_iff](../../../Rule30/GridDelayFiveLevel.lean)
proves both directions. This description needs neither a table of
addresses nor an elapsed tick count. The scan distance is unbounded.

Call a level j ready whenever the marker is present and every ray
strictly between `tap j` and −1 is low. This includes the case where
the tap itself is low. The gap test succeeds exactly every `8 × 2^j`
ticks. At each such visit let d be the actual bit on `tap j`. It
toggles by the next visit. That next visit is ready for level j+1
exactly if d was high. The next deeper bit has also been updated by
XOR with d and a fixed polarity for this level. These statements are
[Five.timing and Five.signal](../../../Rule30/GridDelayFiveLevel.lean).

The current bit has an immediate use too. Name the three consecutive
cells west of it p, q, z. When the three cells east of d are low,
[Five.local_op](../../../Rule30/GridDelayFiveGate.lean) gives

| Time | p | q | z |
| --- | --- | --- | --- |
| Now | p | q | z |
| One tick later | `p XOR d` | `q XOR (p OR d)` | `z XOR (p OR q)` |
| Two ticks later | p | q | `z XOR (d AND (p = q))` |

A blank gap of at least `4n` cells lets this operation repeat n
times with d, p and q unchanged at the start of each operation. The
proof uses only the speed at which the far end of the gap can reach
these cells. `Five.available` proves bursts of any requested length
on the five-one orbit. Both choices of d recur together with every
finite assignment on deeper taps. These deeper taps can be widely
spaced. They need not coincide with p, q or z.

There is a separate check that **all sixteen inputs** d, p, q, z
really occur on this orbit. [Five.all_inputs](../../../Rule30/GridDelayFiveStates.lean)
finds them at several positions from −25 to −10, in the first or
second operation of a burst. The [seven sample rows](../../../Rule30/GridDelayFiveSamples.lean)
use ticks 32 through 2,048. The last input appears by tick 2,050.
The proof gives a common repeat interval of `8 × 2^26` ticks for
these samples. It does not require that interval to be minimal.

## Replaying the observations

From the repository root run

```sh
python -m research.general.grid_delay.grid_running --depth 12
python -m unittest discover -s tests/python/general -p 'test_grid_running.py' -v
```

The script [grid_running.py](grid_running.py) evolves one integer
whose low bit is the westernmost simulated ray. No discarded bits from
farther west can reach the displayed strip. The tests compare two
complete cycles of the first twelve bits, check the marker at every
tick, and exercise both unmodified and deliberately changed rows.

## Limits

The motion of the observation window matters. A stationary observer
cannot follow this controller just by applying the same predicate at a
fixed spatial site. The unbounded sequence of addresses gives
recurring generated data. The construction has no arbitrary user
program, no head that can pass data east in the moving frame and no
proved halt signal. For a different installation that accepts literal
input words and calculates with them, see the [pulse receivers](RECEIVERS.md).
