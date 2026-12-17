# One physically selected two-counter instruction in eight ticks

Choose any finite program and any valid starting record. A single
Rule 30 row with blank tails emits the next label and all updated
digits at tick 8. Site 8 at that tick says whether the destination
is a halt instruction.

The raw outputs are at fixed sites for **both exits of every test**.
The decoder uses just the number of labels and the number of input
digits. It never checks the old counters, instruction or branch
answer. This removes the external lane selection of the
[seven-tick panel](../tile/README.md).

This circuit takes one step. Repeating it still requires external
copying into a new circuit. The halt bit is sampled at tick 8.
A fixed all-tick detector for an arbitrary program remains open.

The [serial version](../chain/README.md) uses just one physical decision
for the entire instruction. It emits one bit every eight ticks.

## Layout

For M labels and n [base-six digits](../overview/README.md) there are
1 + M + 3(n + 1) slots, each 17 sites wide. Slot i starts at 17i.

| Slot | Output at 17i + 8 on tick 8 |
| --- | --- |
| 0 | Destination is a halt instruction |
| 1 + q | Destination is label q |
| 1 + M + 3j + k | Bit k of digit j, in increasing order of binary weight |

For each slot the encoder chooses a template and four input bits.
Each bit is a program constant or a projection of **one** digit.
No input site combines distinct digits. When two adjacent values
are needed, the circuit brings together their separate projections.
The encoder copies low-digit information into every slot. As a
result each output has its own physical copy of the condition.

For an X test the input is the low bit of the low digit. For a Y
test it is the two bits of that digit modulo three. On tick 1 the
cell at offset 11 in every slot is high precisely on the positive
exit. Increments always give a high flag, and halts give a low one.

## The four cones

The template is a 17-bit integer, low bit on the left. Put x, y, z,
w at the stated sites. On tick 1 the first three templates have flag
¬x. The fourth has flag ¬(x ∨ y). At tick 8 the result is the column
selected by that flag.

| Template | x, y, z, w | High flag | Low flag |
| ---: | --- | --- | --- |
| 124546 | 12, 6, 3, 8 | y XOR z | w |
| 124551 | 12, 4, 6, 8 | if y then ¬(z ∨ w) else w | z |
| 104992 | 10, 3, 14, 8 | y ∧ (z ∨ w) | w |
| 124452 | 12, 11, 8, 6 | z | w |

The first three high columns compute the binary bits of 3B + T
where B is a bit and T a trit. Each takes y = B and z = the low bit
of T. The last two take w = the high bit of T. This realizes both
multiplication by 3 and division by 2. The fourth template selects
each bit of 2T + B or a fallback. It also selects the program bits
for the two possible destinations. [The wiring](../../../Rule30/TwoSixCellDigit.lean)
spells out the neighboring positions and verifies all cases.

[The cone proof](../../../Rule30/TwoSixCell.lean) includes an intervention.
Overwriting offset 11 on tick 1 forces the indicated output for
every setting of the four inputs. A [single-site edit](../../../Rule30/TwoSixCellArray.lean)
leaves every other slot's reported bit alone. For a decrement,
replacing **all** flag copies selects the corresponding complete
record, including its program label and halt bit. Forcing a
positive exit when the tested counter is empty takes a floor
quotient, which need not represent a legal counter pair.

## Proof and replay

* [Job.physical](../../../Rule30/TwoSixCellWord.lean) establishes the whole
  output row at once, with no intermediate writes.
* [Job.selected_record and Job.stop](../../../Rule30/TwoSixCellRead.lean)
  recover the precise next record and sampled halt condition.
  Job.counterfactual covers the two forced branches.
* Cell.rounds and Cell.equivalent cover repeated fresh installations.
  The input encoder uses the current label to look up the active
  instruction and both possible targets. It needs no decision about
  which exit will be taken.

```sh
lake build Rule30.TwoSixCellRead
python3 -m research two_six_cell 2 1
python3 -m unittest discover -s tests -p test_two_six_cell.py
```

The [example](two_six_cell.py) starts with a 340-site row. Six
installations yield destination labels 1, 0, 1, 0, 2, 3. Only the last
reports halt. [Tests](../../../tests/python/two_six/test_two_six_cell.py) include all 6,480
combinations of opcode and four independent input digits, all gate
interventions, and both exits of both tests. The [cross-check](../../../tests/crosscheck.py)
compares every input site, decision copy and output bit on those
six installations and a further halted step with Lean.
