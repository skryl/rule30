# A persistent signal after a serial program

Every finite [mixed program](BORROW.md) can now leave its last
control bit in a register that rewrites itself forever on **one
ordinary Rule 30 orbit**. A fixed 30-cell pattern distinguishes the
two outcomes at every tick. The pattern detector moves one site left
each tick. A [separate continuation](DOCK.md) gives a stationary alarm for a
program of known duration.

## Reading a run

Let j and j+1 be the two initial state sites. At tick t, look at
sites j−28−t through j+1−t in increasing order. Match exactly

```
010001110101001101100010111101
```

Start at tick zero. There are no matches during execution. If the final
control is false, there are **no matches ever**. If true, the pattern
begins repeating every three ticks from the end of a short guard.
The moving observer only performs a fixed word comparison. It needs
the starting coordinate and direction. It can ignore the program
length, the operands and the arithmetic.

For example, the following programs differ only in the NAND literal.

```sh
make orbit_fast
python3 -m research.general.lamp_stop.borrow_drum 000 7:1 0000
python3 -m research.general.lamp_stop.borrow_drum 000 7:0 0000
python3 -m unittest tests.python.general.test_lamp_stop_borrow_drum
lake build Rule30.LampStopBorrowDrumThird
```

| NAND literal | Last subtraction enabled | Repeating state cell | First pattern matches |
| --- | --- | --- | --- |
| 1 | No | 011 | Never |
| 0 | Yes | 100 | 45, 48, 51, 54, … |

The [replay](borrow_drum.py) samples the same 30 cells relative to the
ray from tick zero. The [Lean theorem](../../../Rule30/LampStopBorrowDrumAlarm.lean)
covers all times. A finite scan alone would leave later false matches
unresolved.

## Why the signal persists

The temporal input to the two-site register consists of program digits,
15 to 17 neutral pairs and the indefinitely repeating pairs 11, 00, 11.
If the register starts a cycle at (0,b), these inputs successively
produce (0,NOT b), (0,NOT b), (0,b). The register recovers its initial
value every three ticks. Replacing its right site at any cycle boundary
selects the duty cycle of every future repetition.

The first 28 detector bits test the next 14 input pairs, via one spatial
comparison on the current row. Their digit sequence, writing 11 as
3 and 00 as 0, is 30330330330330. A [finite calculation and induction](../../../Rule30/LampStopBorrowDrumMarker.lean)
bound every match beginning inside a legal program by 13 digits.
The guard prevents a partial match from spanning the last operation and
the start of the clock. The last two detector bits require the state
(0,1) at that phase. The [same check after three decrements](../../../Rule30/LampStopBorrowDrumThird.lean)
also excludes premature matches on the third output ray when the
continuation supplies the clock. Its proof allows the first eight
readings there to be arbitrary.

## One common western period

The [inverse calculation](../../../Rule30/LampStopBorrowDrum.lean)
recovers the initial half-row from temporal input pairs. On the clock
the inverse follows an 18-step orbit, producing a spatial period of
36 sites. In each orbit the calculation absorbs at least one arbitrary
earlier program digit. Consequently, for an entire program and guard of
N ticks, the [initial row](../../../Rule30/LampStopBorrowDrumLoop.lean)
is fixed to the west of j−36N. The spatial period and phase are common
to all programs. The east of j+1 can be arbitrary. Changing the incoming
control only changes site j+1.

This provides a repeating physical output for an arbitrarily long
**finite** prescribed script. It does not create a second pass over
the computed operand or a general source program that runs for an
unbounded number of instructions.
