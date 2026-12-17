# Five states and one command site per 39 ticks

A Rule 30 packet can execute **every permutation of five states**.
This supplies the non-solvable group needed for width-five branching
programs. It has a fixed stationary alarm and a one-site choice at
each instruction boundary.

A packet occupies eight consecutive cells in increasing site order,
least significant bit first. Each instruction consumes three 19-bit
commands, takes 39 ticks and moves the packet 18 cells left.

| Input state | Packed cells | Bit 0, rotate by 3 | Bit 1, swap 2 and 4 |
|---:|---:|---:|---:|
| 0 | 78 | 3 | 0 |
| 1 | 238 | 4 | 1 |
| 2 | 26 | 0 | 4 |
| 3 | 50 | 1 | 3 |
| 4 | 178 | 2 | 2 |

The commands are `140453, 140453, 140453` or
`402597, 140453, 140453`. The rotation generates the five-cycle.
Conjugating the transposition by powers of the rotation exchanges
vertices of a connected five-cycle, giving the full symmetric group.
The Python test independently enumerates all 120 permutations and
checks every starting packet by raw Rule 30 turns.

## Which bits are independent

[Five.Live.execute](../../../Rule30/TwoFeedbackFive.lean) preserves the exact
packet format and the complete unread tape with arbitrary cells to the
right. The command at a launch is the cell immediately left of the
packet. Its other 18 bits protect the next tape even when the command
bit is inverted. [Five.single](../../../Rule30/TwoFeedbackFiveWire.lean) proves
that changing the first instruction changes exactly that one initial
site. [Five.probe](../../../Rule30/TwoFeedbackFiveProbe.lean) proves that a
single inversion at any launch has precisely the alarm behavior of the
word with that instruction complemented, at the same absolute date.

The input compiler inverts the command stream on the left. Changing
a later bit can change several initial cells. The one-site theorem
for later instructions applies at their launch times. [A slower tape](../serial/README.md) also exposes simultaneous
literal copies of every choice in the initial row. [Nine more keys](../../two/five_maps/README.md)
give all 3,125 transformations in 130 ticks per full update.

## A stationary answer

A fixed [65-command suffix](../../../Rule30/TwoFeedbackFiveSeal.lean) followed
by 41 clocks converts state zero and the four other states to the
two terminal packets of the branch-machine detector. It expands the
guaranteed output width from 8 to at least 102. The detector reads
sites −64 through 72. The right tail is blank and the left tail
alternates.

For L instructions, put N = 3L + 106. [Five.pulse](../../../Rule30/TwoFeedbackFiveAlarm.lean)
proves the detector fires exactly at tick `13*(N+d)+4` if the result
is state zero, and never otherwise. The length-only bound uses
d = 2048N clock turns. The shorter `pulseAt` uses any multiple of eight
passing the finite guard check. Python starts at the smallest such
multiple satisfying 6d ≥ 7N. It checks the whole guard before launch.

```sh
lake build Rule30.TwoFeedbackFiveProbe
python3 -m unittest discover -s tests -p 'test_two_feedback_five.py'
python3 -m research two_feedback_five 0
python3 -m research two_feedback_five 0 --edit 0
```

The first run sends 2 to 0 and hits at tick 3,085. The edit sends
2 to 4 and suppresses the alarm. In Python, `evaluate` runs the abstract
permutations, `execute` evolves each slot using the certified eight-cell
return, and `replay` follows one uninterrupted light cone from the
initial board through the terminal exclusion time.
