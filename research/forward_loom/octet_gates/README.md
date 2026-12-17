# A live NAND reads the oldest Octet bit

[Octet](../octet/README.md) stores eight arrivals in one moving
window. Rule 30 now combines the oldest of those arrivals, A, with
a second arrival, F, written **50 ticks later**. At one physical cell
the first operand appears, then the second, then their NAND.

## Watch site −26

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_octet_gates --nand 1 1
python3 -m research forward_loom_octet_gates --nand 1 1 --replace 0 1
```

The normal example starts the admission stream with a zero. Six
successive writes then produce A, four zeros and F. In this example
both A and F are high.

| Tick | Site | Value |
| --- | --- | --- |
| 10 | −8 | A is admitted |
| 60 | −48 | F is admitted |
| 80 | −25 | NOT A, the older input wire |
| 81 | −27 | NOT F, the newer input wire |
| 81 | −26 | A |
| 82 | −26 | F |
| 84 | −26 | NAND(A,F) |

The second command changes only the older wire, at −25 on tick 80.
The readout at −26 becomes 0, 1, 1. Either wire may be changed
independently. The Lean theorem covers all sixteen combinations of
actual and replacement inputs. The edits are causal checks. The
ordinary gate requires none.

## All sixteen binary functions

```sh
python3 -m research forward_loom_octet_gates
python3 -m unittest discover -s tests -p test_forward_loom_octet_gates.py
lake build Rule30.ForwardLoomOctetNand
```

This replay runs the 64 input and function combinations in succession
on **one unedited trajectory**. The same six slots carry A, B, C, D,
E and F in chronological order. The four intervening admissions
B through E and the observation time select the binary function.
If A is written on tick T at site s, every listed answer is one raw
cell at **s − 18**. Two further admissions after F are unrestricted.
The opcode is the integer whose bit `2*A+F` is the desired output.

| Opcode | Function | B C D E | Tick after T |
| --- | --- | --- | --- |
| 0 | 0 | 0000 | 70 |
| 1 | NOR | 1101 | 73 |
| 2 | NOT A AND F | 0010 | 79 |
| 3 | NOT A | 1101 | 71 |
| 4 | A AND NOT F | 0100 | 73 |
| 5 | NOT F | 0010 | 72 |
| 6 | XOR | 1101 | 72 |
| 7 | NAND | 0000 | 74 |
| 8 | AND | 1101 | 74 |
| 9 | XNOR | 1100 | 72 |
| 10 | F | 0000 | 72 |
| 11 | A implies F | 0000 | 76 |
| 12 | A | 0000 | 71 |
| 13 | F implies A | 0000 | 73 |
| 14 | OR | 0100 | 75 |
| 15 | 1 | 0010 | 70 |

[Station.logic](../../../Rule30/ForwardLoomOctetGates.lean) proves the table
for any turn and all compatible settings of earlier and later
admissions. [Station.nand and Station.test](../../../Rule30/ForwardLoomOctetNand.lean)
prove the same-site trace and the two-wire intervention, in namespace
`Rule30.ForwardLoom.Octet`.

At T + 70 the NAND inlet consists of nine consecutive cells centered
on the output site. In increasing site order the cells contain

```text
!F  0  F  1  0  !A  0  0  1
```

One ordinary step gives the middle seven cells

```text
1  1  !F  A  !A  !A  1
```

The center then reads F on the next step and NAND on the third step
from this seven-cell pattern.

The pin stream is driven by preset XOR masks, so the compiler can
request any sequence of operands and control bits. No gate answer
is needed for that installation. The output site depends on where
the selected group starts and moves between groups. Reading the
requested truth table uses an external choice of tick. Wiring a
result back to the writer and deriving an intrinsic halt alarm
remain open.
