# Active writes for all 256 three-input functions

Choose a Boolean function F and start with two [Lamp](../east_lamp/README.md)
records A and B. A appears on an actual Pitch lamp. Three ordinary
[Gate](../east_lamp_gate/README.md) slots rearrange the two records. The
fourth slot admits C on a [Stream](../east_lamp_stream/README.md) pin and
writes **F(A,B,C)** to the active eastern port. Its result is read in
storage, reaches a later pin and lamp, and is available to further
instructions. The same four-slot program works for every A and B.
All operations, incoming pins and waits are scheduled before tick zero.
The [moving reader](../east_lamp_reader/README.md) adds a fifth slot
to expose the result and its next control under one all-tick test.

There are two persistent records. After the write one holds F(A,B,C).
The other records whether this function is sensitive to C with the
current A and B. The [separate three-bit register](../east_lamp_three/README.md)
also exhibits all 256 functions, at passive taps, with a different
update and timing.

## Why four slots suffice

For a binary gate g the register changes from (A,B) to (B,g(A,B)).
Compose exactly three such gates. This realizes every one of the
256 transformations of four states. There are 16 distinct maps after
one gate, 144 after two, and 256 after three. The bound is sharp.
For instance a target pair (0,A) forces the first write of a two-gate
attempt to be zero, leaving the second gate no access to A.

Define U = F(A,B,0) and V = F(A,B,0) XOR F(A,B,1). Use the three-gate
compiler to prepare (U,V). The controlled input slot produces

    (V, U XOR (V AND C)) = (V, F(A,B,C)).

An infinite schedule can choose a new F and C every four slots. This
consumes a supplied input stream. It does not provide an unbounded
number of simultaneously live, generated operands.

## Majority

Number the truth table bits by 4A + 2B + C. Hexadecimal e8 is majority.
The three instructions 644 compute (A AND B, A XOR B). V admits a high
input and U admits a low input. Thus 644V tests majority with C high.
With A high and B low the returned pair is 11.

| Event with no waits | Tick | Site |
|---|---:|---:|
| A at the lamp | 3,596 | −1,657 |
| B at the next pin | 12,090 | −5,581 |
| C at admission | 32,955 | −15,211 |
| Answer at the port | 36,192 | −16,199 |
| Answer in storage | 37,245 | −16,684 |
| Sensitivity bit at the pin | 37,830 | −17,461 |
| Answer at the pin | 46,410 | −21,421 |
| Answer at the lamp | 46,496 | −21,457 |

In a separate comparison flip only the physical A lamp. This changes
the first operand throughout the calculation and leaves B and C intact.
One can also replace only the C pin or perform both tests on the same
run. For every case the active register is restored with the expected
sensitivity bit and answer. The unread program stays intact. Waits
of any number of 100 Pitch blocks can follow each of the four slots.

## Verification

[Logic](../../../Rule30/DrumEastLampStreamLogic.lean) checks the three-instruction
[table](../../../Rule30/DrumEastLampStreamLogicTable.lean) with `certified`.
The theorems `allPairs`, `transformation` and `sharp` give synthesis,
arbitrary consecutive maps and the lower bound. `allFunctions`, `group`,
`Group.advanced`, `Group.physical` and `Group.diagnostic` handle the
three-input case and the two interventions. `Group.experiment` places
both interventions and both returns on the physical Pitch grid.
All live in
`Rule30.DrumEast.Lamp.Stream.Logic`.

The replay prints the four instructions, the six lamps and ports
including two final copy slots, and the returned pair.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_logic e8 101
python -m research drum_east_lamp_logic e8 101 --lamp
python -m research drum_east_lamp_logic 96 101 --lamp --pin --waits 1 0 1 0
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
lake build Rule30.DrumEastLampStreamLogic
PYTHONPATH=. python scripts/drum_east_lamp_synthesis.py | cmp - Rule30/DrumEastLampStreamLogicTable.lean
```
