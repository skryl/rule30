# Subtracting while retaining two program labels

A stationary instruction reads a binary operand once, least significant
bit first. Its incoming trit selects whether to debit the amount. The
physical subtraction writes every difference bit and carries **both the
incoming label and the live borrow** into the next digit. The final
four-way lookup can choose either active label or the halt state. The
instruction then returns to the original trit station.

`Rule30.DoubleTapeThreeBorrowPair` imports the proofs. Names are under
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three` unless indicated.

## One bit per 52 ticks

Trit 0 denotes halt. Trit 1 corresponds to Boolean true and trit 2
to false. The trit enters the [five-state packet device](../../two/five_pass/README.md)
through `Cards.release`. A ten-command table sets the initial borrow
independently for each active trit.

| Active trit | Packet for borrow 0 | Packet for borrow 1 |
|---|---:|---:|
| 1 | 2 | 4 |
| 2 | 1 | 3 |

The first command of each digit is 435046 for zero and 172902 for one,
then three commands of 140453 follow. The first commands differ only at
bit 18. On packets 1 through 4 the zero command preserves all four
possibilities. The one command merges 3 into 1 and 4 into 2. Thus the
outgoing borrow is b AND (NOT d), for incoming borrow b and digit d.
The label survives even when a one clears the borrow.

For bit i, put t = 169 + 52i and x = −80 − 24i relative to instruction
entry. The following are physical samples from one unmodified row.

| Tick | Site | Value |
|---:|---:|---|
| t | x − 1 | NOT d |
| t | x + 3 | NOT b |
| t + 3 | x + 2 | d XOR b |
| t + 4 | x + 1 | d XOR b |
| t + 52 | x − 21 | NOT outgoing borrow |

`Two.Feedback.Five.PairLatch.Active.balance` proves that the words
assembled from these sites satisfy

```text
written + initial borrow = operand + 2^width × final borrow
```

The final borrow equals initial borrow AND (operand = 0). The raw
operand pin at each digit time is mutable independently of the remaining
program by `Active.edit`. The initial row uses inverse compilation.
Changing an operand digit can therefore change several cells on the
initial tape. Each digit supplies only one literal command at execution.

## Arbitrary device return

`Glide.send` extends any ordinary trit command by 1010n ticks and
909n tape cells, shifting its return 101n cells east. The proof follows
the right-moving marker for 101n additional ten-tick legs. At the shifted
cut the background is again in phase. One lower preimage serves every
incoming trit and leaves the requested next tape available.

`Loop.send` balances the westward motion of **any** five-state device.
For device cost D in 13-tick turns, take the least nonnegative r with
D ≤ 54 + 101r. Extra 140453 commands pad to exactly that cost. Each
rotates the packet by one, which the output table undoes while also
compensating the last trit rotation. The extended key uses n = 4 + 6r,
so the total east and west displacements cancel. The time and consumed
tape are both 5758 + 7373r. The decoder is any function from the five
packets to the three trits. A binary debit has D = 10 + 4 × width.
Widths 0 through 11 fit the shortest return.

`Borrow.send` and `Borrow.live` connect the digit observations to
this return. All 81 tables from four outcomes to three trits are
available. The augmented `Cycle` accepts arbitrary mixtures of these
devices, ordinary trit keys and the earlier base-four debits. The
[fixed alarm](../three_signal/README.md) applies to all mixtures
with a common duration bound. The alarm parameter m = 6 suffices
for any sequence of the shortest binary debits.

## Physical feedback

`Borrow.flip` changes only the newly written difference at tick t + 4,
site x + 1 for any zero input digit. This reverses the outgoing borrow,
preserves the live label, and leaves the higher operand and the whole
continuation available. If the whole operand is zero, the opposite
classification returns at the same time for an edit at **any** digit.

`Borrow.pair` and `Borrow.guardedPair` use a first subtraction on X
to change the second enable on Y. The first instruction decrements X
and exchanges the two labels on underflow. The second decrements Y only
in state 1. `Borrow.sensitive` proves that, for X = 0 and Y positive,
the single written-bit edit changes Y's written amount by exactly one.
The two executions use the same fresh Y and are both ready for the next
instruction.

This is a physical arithmetic branch with retained control. The
magnitude is written at staggered spacetime sites. Loading those
written magnitudes as future operands without a fresh tape remains
open.

## Replay

```python
from research.double_tape.three_borrow.double_tape_three_borrow import Borrow, replay

program = (Borrow(11, 0), Borrow(12, 327, (True, False), (1, 1, 2, 2)))
a, b = replay(program, 1)
c, d = replay(program, 1, edit=(0, 7))
assert (a.after, b.written) == (2, 327)
assert (c.after, d.written) == (1, 326)
assert b.tick == d.tick == 18889
```

`replay` samples every operand pin, both observations of every difference,
every borrow packet, the moving trit and every stationary return.
`patch(..., guard=6).hits()` checks the full guarded detector at each tick.
The replay also supports arbitrary exterior periods.

```sh
lake build Rule30.DoubleTapeThreeBorrowPair
python3 -m unittest discover -s tests -p test_double_tape_three_borrow.py -v
```
