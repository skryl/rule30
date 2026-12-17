# A recurring Tern return with arbitrary delay extension

Start in **phase zero** on a single ordinary Rule 30 orbit. Every
39-tick block obeys [Tern's local table](../../penta/tern_window/README.md). A
designated earlier lamp physically controls a later input pin, with
unbounded choice of delay. The orbit can run indefinitely. No bit is
assigned after initialization.

For each chosen n ≥ 0, one round takes L = 8+5n blocks. A block j
begins at tick 39j with the pin at site −1−18j. The lamp is the same
site eight ticks later.

| Within round r | Behavior |
| --- | --- |
| Blocks 0, 5, …, 5n | Each of these lamps displays the same bit. |
| Block 4+5n | The pin equals that bit. |
| Every other block | The pin is low. |
| Next round | The stored bit is complemented. |

Block numbers in this table are relative to the beginning of the round.
The absolute launch and arrival blocks are Lr+5k and Lr+4+5n, with
0 ≤ k ≤ n. The first launch is 148+195n ticks before its arrival.

For example, n = 1 puts the first two lamps at ticks 8 and 203.
The first delivery occurs at tick 351. The phase-zero start gives
successive arrival bits 0, 1, 0, 1, … . Starting instead at phase 4
gives 1, 0, 1, 0, … with the same western tape. For each n the west is
ultimately periodic and the east from site 8 onward is arbitrary.

## How we know the connection is active

In a separate diagnostic run, invert just **one** designated lamp in
any round. The arrival bit in that round reverses. Every later round's
arrival bit reverses as well. The proof checks the exchanged 11-cell
state immediately after the edited block. The unread commands survive,
so the subsequent blocks can continue on the other branch.

These n+1 lamp opportunities form a serial path through one bit of
state. They are not independent copies immune to erasure. The ordinary
orbit alternates two possible round states. No unbounded queue or
general three-child schedule is implemented here.

## Inside a round

Seven different blocks share a register that begins three cells west of
the Tern phase packet. Each block consumes three 19-cell commands. A
five-block wait, E U V W R, retains the bit while rotating the packet
through the five low-command phases. The round takes n such waits and
then the following eight blocks.

| Block | E | U | V | D | H | V | W | R | Next E |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Phase from 0 | 0 | 3 | 1 | 4 | 2 | 0 | 3 | 1 | 4 |
| Phase from 4 | 4 | 2 | 0 | 3 | 1 | 1 | 4 | 2 | 0 |

Only H can receive a high pin. For the phase-4 start, H begins in
phase 1 and the high keeps it in phase 1. For the phase-zero start, H
begins in phase 2 and the low advances it to phase 0. Both paths have
the exact eight physical packet cells required by Tern.

## Verification

* [Table](../../../Rule30/DrumLatchTable.lean), [Block](../../../Rule30/DrumLatchBlock.lean)
  and [Flip](../../../Rule30/DrumLatchFlip.lean) certify the local physics and
  the effect of the lamp intervention.
* [Trace](../../../Rule30/DrumLatchTrace.lean), [Period](../../../Rule30/DrumLatchPeriod.lean)
  and [Live](../../../Rule30/DrumLatchLive.lean) prove composition, delay and
  repeated operation.
* [Coordinates](../../../Rule30/DrumLatchCoordinates.lean) and
  [Result](../../../Rule30/DrumLatchResult.lean) give the common periodic west
  and the literal cells on the original and edited runs.
* [Tern](../../../Rule30/DrumLatchTern.lean) proves `initial`, `returns`,
  `allPins`, `feedback` and `persistent` in Tern's own definitions.

```sh
python -m research drum_latch --n 7 --rounds 4
python -m unittest discover -s tests -p test_drum_latch.py
```

The finite replay checks the ordinary phase, pin and lamp at every
block, then tests each designated lamp separately against all remaining
arrivals. The theorem covers the infinite run.

## What remains

The phase-zero and local-table clauses of Tern's target are satisfied.
The required supply clause would route many different generated bits
to the full affine schedule of contacts. The present supply rule
delivers one bit per round at a fixed offset. A general Tern Mount and
an intrinsic halt detector remain open.
