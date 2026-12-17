# A one-bank instruction on a fixed pin

A two-counter state with label `q` and values `x,y` has one
canonical word

```text
X repeated 2^x times, Y repeated 2^y times, q
```

For every finite two-counter program, one finite Rule 30 installation
emits exactly the canonical word for the next instruction on the
[Spool pin](../spool/README.md). The clock that halves a bank also
chooses the jump. No stored parity, second bank or broadcast is needed.
**Executing a sequence still requires external reinstallation.**

## Instruction table

Use the current label to look up one of the following substitutions.
Each X and Y contributes the indicated raw frames. The final label
contributes both alternatives. A fixed clock takes frames 0, 2, 4, …

| Instruction | X | Y | Last two frames |
|---|---|---|---|
| Increment X | XXXX | YY | next, next |
| Increment Y | XX | YYYY | next, next |
| Decrement X | X | YY | nonzero, zero |
| Decrement Y | XX | Y | nonzero, zero |

An increment doubles the selected run. Testing a register with
`k = 2^x` tokens leaves exactly `ceil(k/2)`, including one at zero.
The other run always contributes an even number of frames. Thus the
jump pair starts on an odd frame precisely when the tested register
was zero. Then the reader takes its second member.

For a decrement of X jumping to A or B the two following examples
show raw and selected frames. Both use the same instruction table.

| Input | Raw replacement | Selected |
|---|---|---|
| X Y q | X Y Y A B | X Y B |
| X X Y q | X X Y Y A B | X Y A |

The [step theorem](../../../Rule30/MovingReelNeedleStep.lean) covers both
axes, arbitrary exponents and all jumps. It changes the tape format
from [Spindle](../spindle/README.md), which preserves both Twin banks
and all inert positions.

## Physical interface

The original word occupies odd frames of an initial archive. The
replacement follows it on the same pin. Two copies of the end symbol
ensure exactly one is selected. Halt emits just the end symbol on
the selected lane. With `m` labels, digits 0 and 1 mean X and Y,
digit `2+q` means label q, and `m+2` denotes the end.

At most `B = 6n+4` frames are needed for input length
`n = 2^x+2^y+1`, each with `W = floor(log₂(m+3))+2` bits. Site −17
displays bit j of frame i for three ticks beginning at `88(Wi+j)`.
The [row theorem](../../../Rule30/MovingReelNeedleRow.lean) proves injectivity
and one common exterior outside `[−17−2816WB,−17]`.

## What remains external

[Reload](../../../Rule30/MovingReelNeedleReload.lean) takes the selected output,
drops the end symbol and passes those letters directly back to the
same initializer. This gives the correct trajectory, including for
the fixed universal two-counter program. It performs a new installation
at each step. Rule 30 still has to return that word on its own, select
the next table row and deliver a halt event without a polling clock.
Other phases carry unselected letters and real pulses.

```sh
lake build Rule30.MovingReelNeedleReload
python3 -m research moving_reel_needle --x 1 --y 0 --passes 5
python3 -m unittest discover -s tests -p test_moving_reel_needle.py
```

The replay uses only the received letters for reinstallation. It
checks the physical samples separately against a direct counter
interpreter. Add `--full` for the complete patch.
