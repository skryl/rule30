# Two complete instructions on one Twin board

The [Duo](duo.md) construction exposes two consecutive Track commands.
A Twin decrement uses **two commands**, one to sift the banks and one
to broadcast the branch. This construction covers **two arbitrary live
two-counter instructions**, including two decrements in succession.
It compares the full unmarked binary tapes at both instruction boundaries
to literal iterates of the eight-rule cyclic-tag system.

One ordinary Rule 30 initial row has two devices. Its finite patch depends
on the table, starting label and original input banks. It uses one fixed
periodic exterior on each side.

```text
west                                                              east
 fixed alarm ←  Wheel actions  | selected branch 1 | reset | branch 0 | lead | period 5
               v    seam   u   | v  seam  u        |       | v seam u |
                           ← all scans follow this direction
```

* The **western** register emits a row of raw surviving-marker bits
  during the first decrement. A generated marker can be removed at one
  site to change the second decision and the all-time stationary alarm.
* The **eastern** panels expose every raw bit of the input and of both
  subsequent tapes, with both zero tests available at known cells.
  Reading those panels takes an external observer.
* The two halves receive independent copies of the same input. Their
  decisions coincide. The western alarm's only possible firing date
  precedes even the first returning eastern display. A western marker
  edit leaves **every** eastern display unchanged. The alarm cannot be
  interpreted as a reaction to a displayed tape.

The bounds are two source instructions and a fixed-size branch table.
This is **not** an unbounded physical interpreter or a proof of universality.

## What the two bits mean

Each input bank is any word of X, Y and blank tokens with exactly
`2^x` copies of X and `2^y` copies of Y. The two banks may have different
orders and lengths. An increment duplicates each selected token. A
decrement keeps selected tokens of odd rank across the two banks and
turns the others into blanks. The parity of the selected count in
the first bank is the zero test. In the zero case the second bank has
lost its only selected token. The release command adds one at the seam.

```text
                              left       | right
X=1, Y=0 (capacity 5)         XXY..      | XXY..
after first decrement         X.Y..      | X.Y..      X was positive
after second decrement        X.Y..      | X..Y..     X is now zero, restore on right

X=2, Y=0 (capacity 5)         XXXXY      | XXXXY
after first decrement         X.X.Y      | X.X.Y      X was positive
after second decrement        X...Y      | X...Y      X still positive
```

The demonstration table has four labels.

| Label | Operation | Positive or unconditional | Zero |
| --- | --- | --- | --- |
| 0 | decrement X | 1 | 2 |
| 1 | decrement X | 2 | 3 |
| 2 | increment X | 2 | |
| 3 | halt | | |

The first test is identical on every positive X. The second test
distinguishes X=1 from every larger input. Starting at label 0 this
program halts exactly when X=1, so the two-instruction alarm decides
its entire behavior. For general source tables the alarm only tests
the PC reached after two instructions.

## Why two arbitrary instructions fit in a four-state scan

Group each original symbol together with **all** its descendants,
including zero padding, inert frames and shadows. Give the original
seam its own group. Only that group can ever produce a real seam
or broadcast report. In a broadcast command the incoming parity of
any earlier group is zero and the incoming parity of every later
group is the branch bit. The seam group itself is expanded locally
from its start. This eliminates a separate broadcast-prefix register
without discarding any padding.

For each of the two possible first test results `g`, install one
strip. A strip uses the triangular two-bit action from [Duo](duo.md).

```text
lo' = lo XOR event(original symbol)
hi' = hi XOR parity(events of its first-instruction descendants at lo,g)
```

Here an event is the selected register's token in the current phase.
The right-side wiring tag of a symbol depends only on its position
relative to the separator. Neither prefix count is supplied to a slot.
At the original seam the low bit is the first test on both strips.
On the strip that it selects, the high bit is the second test on the
already updated value. The first instruction's chosen PC determines
which axis to test next.

The observer takes fixed masks for the original, once-expanded and
twice-expanded groups. Each mask depends only on the program, starting
PC, slot tag, finite incoming register and branch bits. The panel
headers select the right local group. The reader concatenates the
enabled raw cells. It performs no prefix scans or instruction walks.
The mask tables are finite, enormous, and unrolled for these two steps.

## Where and when

Let `L` be the length of the first bank and `R` that of the second,
`M=L+R+2` the number of initial slots including seam and end marker,
`r` one plus the largest mask length and `B` the Track stride base.
Each slot occupies `S=304*r*(B/2)+76` sites. The eastern patch width
is `W=8+2*S*M+53`. The strip starts relative to its eastern endpoint
`z` are `z-8` and `z-8-S*M-53`. For return number `i` define
`t=30*2^(W+i)-6`. The observer uses i=0,1,2 for the input, first
instruction and second instruction, respectively.

1. Read `g` at tick `t+1`, site `z-8-S*L-6+t+1`.
2. Read the high bit at tick `t`, site `start[g]-S*L-12+t`.
3. Read the chosen strip's enabled masks at tick `t`. The same two
   adjacent dates serve every input at these dimensions.

The western scan uses `m=2*L+1+R` actions followed by a fixed judge.
Its surviving-marker stream is read at tick `21176*(2*j)+16838`,
site `Bank.port m (m-2*j)-5935` for each first-bank token `j`.
The final register is a pair of adjacent sites. The physical detector
tests one fixed 193-cell word at all times. It occurs only at
`Bank.date m` if the resulting PC is stopped. For the equal-size case,
clearing the first marker at tick 16,838 changes the second decision in
both directions without changing the first. These edits are separate
causal diagnostics. The ordinary trial has no intervention.

## Exact scope and checks

* [Path.Result](../../../Rule30/TrackSpoolDuoPathResult.lean) gives the
  complete initial tape, both cyclic-tag iterates at their exact pop
  counts, both framed outputs, decoded states and token growth.
  Those pop counts occur in the comparison, never in the physical clock.
* [Joint.two](../../../Rule30/TrackSpoolDuoPathJoint.lean) proves both
  displays, matching raw control pairs and the stationary test on one
  row. [Bitmap](../../../Rule30/TrackSpoolDuoPathBitmap.lean) identifies
  the surviving markers with the new left bank and proves the timing.
* [Dual.cause](../../../Rule30/LampStopBankDualCause.lean) gives the
  one-bit intervention and its downstream response.
  [Trial](../../../Rule30/TrackSpoolDuoPathTrial.lean) proves that
  this edit cannot change the external displays. The concrete
  [example](../../../Rule30/TrackSpoolDuoPathExample.lean) combines
  these results for the four-label table.
* [Fixed.two](../../../Rule30/TrackSpoolDuoPathFixed.lean) specializes
  the result to the fixed universal **source** compiler. Every encoded
  caller starts at interpreter label 3 with X at least 7. The first two
  interpreter instructions are 3→4→5 and cannot trigger this detector,
  even when the supplied program halts immediately. The unbounded
  equivalence of the source compiler is separate.
* [twins.py](twins.py) replays the eastern strips in compressed form.
  It compares complete runs of raw bits against independent binary
  selections and substitutions. It does not step through the enormous
  absolute panel dates or simulate the western alarm.

```sh
python -m research.track.spool.twins --x 1 --y 0 --capacity 5
python -m research.track.spool.twins --x 2 --y 0 --capacity 5
python -m unittest discover -s tests/python/track -p test_track_spool_twins.py
```

The missing step is a reusable transition. The new banks must feed a
new physical computation at the selected PC with no preinstalled bound
on the number of instructions. Extending the mask table by a fixed
number of instructions alone does not provide that feedback.
