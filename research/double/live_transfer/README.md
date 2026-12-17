# Transferring a counter in each direction

[The program](../../../Rule30/DoubleLiveTransfer.lean) moves all of X into Y,
then moves all of Y back into X. It alternates two labels on the return
trip. An even final label halts. An odd final label enters an endless
loop incrementing X. Both loops and the infinite exit run in one Rule
30 evolution with no changes to the row. Each input is a pair of
arbitrary natural numbers, including zero.

For example, from (2, 2) the outward loop visits (1, 3) and (0, 4).
The return loop visits (1, 3), (2, 2), (3, 1) and (4, 0). The 67-cell
halt word appears once, at tick 571. From (2, 3) the return loop ends
at (5, 0) and the register then grows without bound.

```sh
python3 -m research double_live_transfer 2 2
python3 -m research double_live_transfer 2 3 --payload 0xff
python3 -m unittest discover -s tests -p 'test_double_live_transfer.py' -v
lake build Rule30.DoubleLiveTransferEdit
```

## The eight control labels

Each label names one instruction of the [ordinary two-counter
machine](../../../Rule30/TwoMachine.lean). The two decrement operations subtract
one on a positive operand. On zero they leave the register unchanged.

| Label | Operation | Positive or unconditional exit | Zero exit |
| --- | --- | --- | --- |
| drain | Test X | addY in 1 tick | back0 in 130 ticks |
| addY | Increment Y | drain in 63 ticks | |
| back0 | Test Y | addX0 in 1 tick | stop in 57 ticks |
| addX0 | Increment X | back1 in 63 ticks | |
| back1 | Test Y | addX1 in 1 tick | grow in 57 ticks |
| addX1 | Increment X | back0 in 63 ticks | |
| grow | Increment X | grow in 192 ticks | |
| stop | Halt | | |

At an instruction boundary, sites 0, −66, −67 and −95 identify the
current label. Site −121 gives the operand test. It is high on zero X,
positive Y at back0, and zero Y at back1. The [observer](../../../Rule30/DoubleLiveTransferControl.lean)
uses those five sites to determine the next label and the delay to
it. The observer starts at tick zero and remembers when to sample
again. Between checkpoints the four label taps need not identify an
instruction.

A separate [fixed detector](../live/README.md) monitors sites −64 through
2 continuously. With input (i, j), the theorem `alarm_at` gives its
exact firing set. There is one hit at `64*(2*i+j+2)+59` if i+j is
even, and none otherwise. The proof excludes false hits during every
instruction and after the unique hit.

## The two layouts

The [input encoder](../../../Rule30/DoubleLiveTransferTape.lean) loads the
following two finite strings into the [bead representation](../live/README.md).
Both continue with zero beads.

```
B = 1^i 10 (10)^i (10)^j 10
C = (11)^i 1^j 111
```

Every unit contributes fixed blocks. Neither the parity nor the
result of any comparison is computed by the encoder. The left tail
is alternating and the right tail is blank. The rightmost one begins
at site `1+64*(i+2*j)`. All positions strictly between zero and this
edge may hold arbitrary data. The `--payload` argument fills those
positions, least significant bit first.

[The layout theorems](../../../Rule30/DoubleLiveTransferReturn.lean) prescribe
the entire nonpositive half-row and the moving edge. On the outward
leg, after any n completed transfers with n ≤ i, the nonpositive
half-row is exactly the fresh encoding of (i−n, j+n). The edge is
also at its fresh position. There is no requirement to erase the
intermediate positive cells. When X reaches zero, 128 ticks prepare
the return layout and two more ticks reach the first Y test.

In the return layout with current registers X and Y, B is the word
`(10)^(X+Y+1)` with the first X symbols removed. C contains exactly
Y+1 ones. The edge is at `129+64*(3*X+2*Y)`, measured two ticks
before the Y test. The theorem `Homeward.after` gives the full layout
for (X+n, Y−n) after 64n ticks for any n ≤ Y. This leg can also be
entered independently with any X and Y and any positive interior.

## Reading a snapshot

[The reader](../../../Rule30/DoubleLiveTransferRead.lean) uses only the current
row at a checkpoint. If R bounds its right support, sites −R−120
through R suffice, by [`Free.cropped`](../../../Rule30/DoubleLiveTransferFree.lean).
The reader finds the last one, at r, then sets U = floor(r/64).

| Label | Value of U | Count from the snapshot |
| --- | --- | --- |
| drain | X + 2Y | X |
| addY | X + 1 + 2Y | X |
| back0 or back1 | 2 + 3X + 2Y | Y |
| addX0 or addX1 | 4 + 3X + 2Y | Y |
| grow or stop | 2 + 3X | Y = 0 |

For a decrement instruction the count is the first k whose site
zero is high after `64*k+121` ticks. For an increment in the transfer
loops the offset is 184. This bounded calculation on a copy of the
snapshot stops at U. The other register follows by arithmetic.
`Free.unique` proves that no row represents two different configurations.
The [Python replay](double_live_transfer.py) reads the five control
taps on one trajectory. It separately decodes the register values
from cropped snapshots without access to the input pair or elapsed time.

## One-cell interventions

[The intervention proof](../../../Rule30/DoubleLiveTransferEdit.lean) flips
only the tested cell −121 and leaves the control taps unchanged at
that instant. It compares the original and perturbed rows at fixed
later times.

* A positive X test changes both the next label and next operand
  reading 64 ticks later. At zero X the edit changes the first Y test
  130 ticks later.
* A positive Y test changes the next label 64 ticks later. At zero Y
  the edit changes the terminal label 57 ticks later.
* In the even Y phase, writing that cell selects which 67-cell word
  appears after 57 ticks. Neither occurs earlier in the interval.

The [finite-cone argument](../../../Rule30/DoubleLiveTransferEditCore.lean)
also covers the 130-tick case where the cone extends into the
arbitrary positive interior. These interventions are separate
causal checks. The perturbed row need not remain a valid machine state.

## Scope

`freeSimulation` proves the instruction simulation for this program.
Each transfer pair restores a full register layout. The input already
contains enough beads for both loops, and the sum is conserved through
the round trip. The clock and countdown consume their symbols in a
fixed order. The unbounded growth exit uses the moving edge. Restarting
a transfer after that growth, or selecting arbitrary subsequent
instructions using a computed branch, remains open.
