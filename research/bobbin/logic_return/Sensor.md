# A 25-entry Boolean lookup in four binary sweeps

Choose **any** table of 25 flags. Compile it once and prepend N copies
of the same ten-bit block for the desired nonnegative input N. After
four sweeps of the five-appendant cyclic-tag source, the third binary
cell from the end is the flag at N modulo 25.

[Sensor.bit](../../../Rule30/BobbinLogicReturnCutBoolean.lean) proves
this for all tables and all inputs in Lean. No host program reads
intermediate phases, branches on a decoded value or inserts a new tape.
This is a single use of the table. The proof supplies no regeneration
of the controller, persistent halt alarm or universality theorem.

## Example

Set flags 2, 3, 5, 7, 11, 13, 17, 19 and 23, the prime residues between
zero and 24. Input 57 selects flag 7. The last binary block is 00110,
so its middle bit is one. The [literal replay](bobbin_logic_return_cut_sensor.py)
uses ordinary appendants at every command, including zero positions.

| Whole sweeps | Commands | Binary cells |
|---:|---:|---:|
| 0 | 0 | 14,095 |
| 1 | 14,095 | 8,247 |
| 2 | 22,342 | 5,437 |
| 3 | 27,779 | 5,793 |
| 4 | 33,572 | 5,477 |

## How it works

### Address

Write N = 25n + 5b + a. A slot of type d is five cells with one high
at zero-based index d. The input block is 32, or 00010 followed by
00100. A 3 emits no high and advances the write cursor modulo five.
Five copies of 32 emit 23401. As in the [cut register](Cut.md), the
first two cursors for the data are

```text
a
q = a + b + [a ≥ 2]  modulo five
```

These coordinates distinguish every pair of low digits. [Address](../../../Rule30/BobbinLogicReturnCutAddress.lean)
checks that 25 copies restore all three incoming phases. The quotient n
can be arbitrarily large and never changes the selected response.

### Sensor packets

A packet is programmed by its first generation of highs at phase zero.
The [basic packet](../../../Rule30/BobbinLogicReturnCutSensor.lean) uses

```text
131111333333000300330001111010
```

It preserves a and q. It adds one to the third phase at (0,0), subtracts
one at (0,1) and makes no change at the other 23 addresses. Translating
and rotating this string gives a packet for any row and any adjacent
pair of columns. Concatenation adds the effects because both early
phases are preserved. For each row, install packet multiplicities equal
to the successive partial sums of the first four desired changes.
[The compiler](../../../Rule30/BobbinLogicReturnCutTable.lean) realizes
all four independently. The fifth change makes the row sum zero.

### An actual output bit

A fixed [probe](../../../Rule30/BobbinLogicReturnCutProbe.lean) at the
end of the controller preserves those early phases. It has a final
high on the third sweep whose residue is the selected phase plus a
known offset. The compiler compensates both that offset and the
baseline phase from the data. Two residue choices for each output
make it possible to program **all 25 flags**.

| Flag | First residue | Its appendant | Second residue | Its appendant |
|---|---:|---|---:|---|
| 0 | 0 | 10000 | 2 | 01000 |
| 1 | 4 | 00110 | 1 | 00100 |

Switching to the second residue always adds two modulo five. For each
row, switch the first k entries, where k from zero through four makes
the sum of requested phase changes zero. Both appendants for each flag
agree in their middle bit. The probe's last high emits the last
appendant on sweep four, giving a fixed position in the raw binary queue.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cut_sensor 57
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cut_sensor
lake build Rule30.BobbinLogicReturnCutBoolean
```
