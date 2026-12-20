# From a moving logic gate to a stationary comparison

Five independent input cells feed a moving signal. A fixed receiver
accepts that signal at **site 7**, then uses it as the initial bit
of a [stationary register program](WRITE.md). One fixed 28-cell
detector can be watched from the first tick onward. The entire
circuit runs in ordinary Rule 30 with no changes during execution.

## What is calculated

Choose any nonnegative flight count k. Set T = 14 + 2k and
A = T − 1. From site A through A + 8 the initial cells are

```text
1 0 B G H D L 1 0
```

The five letters are literal bits. Everything east of these nine
cells is free. The input writes the complement of F at site A at
tick 8, where F follows this table.

| Condition | F |
| --- | --- |
| G or H is high | NOT B |
| G and H are low, L is high | B |
| G, H and L are low | (NOT D) AND (NOT B) |

The signal then travels one site west per tick. It alternates
polarity every two ticks. At T, site 7 equals F for even k and its
complement for odd k. The stationary program receives that bit at
site −19 at tick T + 97. For any command n counted from zero, a
high READ gives one report at T + 193 + 288n. There are no other
reports. The detector is the word `0010101011000111100110000100`
at sites −36 through −9.

## Why the signal is causal

At each tick t from 8 through T, the live sign occupies site
7 + T − t. The cell immediately to its west is low at every
remaining step before contact. In Rule 30, that means a change to
the sign propagates west without losing its effect. Flipping any
**one** of these cells as a diagnostic switches the delivered bit.
The entire command tape stays unchanged. This includes a change at
the very first gate output, long before the receiver starts.

For example, subtract a word from itself with the delivered bit as
an incoming borrow. Every digit must propagate the incoming borrow.
After any width w, a final READ signals exactly when that bit was 1.
Flipping any sign cell in flight changes whether an alarm ever occurs.
For unequal operands the general test is A₁ < B₁ + borrow, where
A₁ and B₁ are the unsigned word values. Addition is also supported
with the corresponding overflow test.

## Timing and limits

The western receiver is installed once for a chosen flight length
and program. Its last four boundary pairs are 3, 2, 1, 1 in low-bit
first packing, preceded by zeros. These are identical for all 32
input combinations and all eastern continuations. Its position
and preparation use the flight length, so choosing a longer flight
requires a different setup. The detector itself never consults a
clock or moves.

The same input can run a [second controller](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkLink.lean)
to the east. This is a split at the input. A future result from
that eastern controller would need its own return path.
Arbitrarily long transmission and arithmetic do not establish
universality.

| Proof | Result |
| --- | --- |
| [Gate](../../../Rule30/TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkGate.lean) and [clock](../../../Rule30/LampStopBorrowToggleContactForkClock.lean) | The computed bit and shared four-pair boundary history |
| [Approach](../../../Rule30/LampStopBorrowToggleContactForkPast.lean) and [contact](../../../Rule30/LampStopBorrowToggleContactForkRun.lean) | No earlier hits, delivery at site 7, and fixed alternating western stock for finite programs |
| [Sign path](../../../Rule30/LampStopBorrowToggleContactForkRay.lean) | A one-site edit at any tick from 8 through T inverts the initial register |
| [Comparison](../../../Rule30/LampStopBorrowToggleContactForkMath.lean) | Exact timing or permanent silence for subtraction and overflow, including the one-cell experiment |

## Replay

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lamp_stop.borrow_toggle_fork 00000 --script RFR --flight 4
python3 -m research.general.lamp_stop.borrow_toggle_fork 00000 --subtract 4 5 5 --flight 10000
python3 -m research.general.lamp_stop.borrow_toggle_fork 00000 --subtract 4 5 5 --flight 10000 --change 8
python3 -m unittest tests.python.general.test_lamp_stop_borrow_toggle_fork
lake build Rule30.LampStopBorrowToggleContactForkMath
```

The first example reports at tick 215. The second carries a high
through four subtraction digits and reports at tick 21,359. The
third changes one generated cell and has no hit. Replay observes a
finite interval. The Lean theorem excludes all later hits as well.
