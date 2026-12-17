# Choosing the arithmetic bank with a physical program label

The same initial instruction tape takes a live trit and two binary
operands. Trit 1 selects X, trit 2 selects Y, and trit 0 denotes halt.
The selected bank can be decremented while the other bank is copied.
The final label and borrow select one of four independent trit outputs.
Every branch returns to the original site on the same tick.

The main import is `Rule30.DoubleTapeThreePickPair`. The command is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Pick`, and the digit
proofs live in `Rule30.Two.Feedback.Five.Pick`.

## Interleaved scan

An instruction supplies each operand once. The binary digits arrive
in the order X₀, Y₀, X₁, Y₁, …, with the least significant pair first.
A [five-state packet](../../two/five_pass/README.md) carries the selector Q and the
borrow B as physical bits 4 and 7.

| Q | B | Packet | Meaning |
|---:|---:|---:|---|
| 0 | 0 | 0 | Copy this digit, no borrow |
| 0 | 1 | 1 | Copy this digit, keep borrow |
| 1 | 0 | 2 | Selected, borrow already cleared |
| 1 | 1 | 4 | Selected, subtract one |

Each digit d takes four 13-tick turns. The first command is 438849
for zero or 176705 for one. These differ at bit 18 alone. The next
commands are 140453, 145803, 140453. The resulting operation is

```text
difference = d XOR (Q AND B)
next Q     = NOT Q
next B     = B AND NOT (Q AND d)
```

For slot j = 2i on X and j = 2i + 1 on Y, set t = 169 + 52j and
x = −80 − 24j relative to the instruction start. `Pick.send` proves
these readings from the same evolving row.

| Tick | Site | Value |
|---:|---:|---|
| t | x − 1 | NOT d |
| t | x + 4 | Q |
| t | x + 7 | B |
| t + 3 | x + 2 | Difference |
| t + 4 | x + 1 | Difference |

The incoming label chooses Q for the first digit. Each label can
independently enable the initial borrow. After each pair the label
is restored. If the selected bank has value A, the other has value C,
and the enable is E, the written values obey

```text
selected output + E = A + 2^width × (E AND A=0)
other output        = C
```

These are `Pick.Trace.selected` and `Pick.Trace.untouched`. The
[stationary loop](../three_borrow/README.md) uses D = 10 + 8 × width
turns before padding. Take the least nonnegative r with D ≤ 54 + 101r.
The period is 5758 + 7373r. Widths up to five pairs fit the shortest
period. All 81 tables from the label and borrow to a trit use the
same timing. `Pick.guardedPair` also supports the stationary
[all-tick detector](../three_signal/README.md).

## One-bit intervention

`Pick.flip` changes only the written difference at tick t + 4,
site x + 1, for a zero input digit in either bank. The suffix now
selects the edited bank with borrow equal to the complement of the
original difference. The next pair and every later date are preserved.
On the selected bank this reverses the borrow. On the unselected
bank it switches the selection and starts a borrow.

`Pick.dispatch` always enables subtraction and exchanges the trits on
underflow. `Pick.sensitive` connects two such commands. Suppose the first
selected value is zero and both operands of the second command are
positive. One edit at **any** digit of the selected first value changes
the second subtraction to the other bank. The same second input words
produce outputs differing by +1 and −1. The complete continuation
survives both runs.

For example, start in trit 1 with (0, 7) at width 5, followed by
(37, 43) at width 6. Editing the written X₂ at tick 381, site −175
changes which operand is decremented in the second command.

| Run | First writes | Trit at 5758 | Second writes | Trit at 18889 |
|---|---|---:|---|---:|
| Ordinary | (31, 7) | 2 | (37, 42) | 2 |
| Edited | (7, 7) | 1 | (36, 43) | 1 |

The edit is a causal test. Ordinary execution requires no intervention.
Each command receives fresh operands from its compiled tape. The two
written words are raw samples during the scan. Carrying those entire
words back as operands of the next command remains open.

```sh
lake build Rule30.DoubleTapeThreePickPair
python3 -m research double_tape_three_pick
python3 -m unittest discover -s tests -p test_double_tape_three_pick.py -v
```
