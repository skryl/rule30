# Programmable writeback through a physical data lamp

Any stream of two-bit updates can run on the same visible
[nine-way stop-card clock](../pitch_logic_nine/README.md). Each update
takes six slots. Its first live data lamp is a physical operand.
Assigning that lamp a value v makes the **entire remaining program**
act as if this instruction had received front v. Ordinary execution
requires no edits.

The two independent inputs are +15 = a and +54 = c on one initial
background. The first register is (c, a). The eastern row from
+2,533 onward is arbitrary. An eventually repeating program admits
an ultimately periodic western supply.

## Instructions and observations

Let U(j) be the two-bit update at instruction j, and R(j) its
incoming register. Each U(j) can be any of the 256 maps from two
bits to two bits. The same row carries the whole computation.

    R(0) = (c, a)
    R(j+1) = U(j)(R(j))

| Cell | Tick | Site |
|---|---:|---:|
| Front b of R(j) | 4,697 + 12,636j | −2,161 − 5,832j |
| Rear q of R(j) | 4,697 + 12,636j | −2,158 − 5,832j |
| NAND(b,q) | 4,697 + 12,636j | −2,156 − 5,832j |
| Source data lamp | 6,655 + 12,636j | −3,061 − 5,832j |

Slots are numbered from the first register. Even slots issue a
gate and odd slots deliver its result. At **every** slot i the
physical front X, rear Q, data lamps D and report lamps A satisfy

    Q(i+1) = Q(i) XOR X(i)
    D(i,k) = X(i) AND (k = 8)
    A(i,k) = X(i) AND (k = 0) AND NOT Q(i)

All 53 interior pins are low. All odd fronts and sampled lamps
are low. The [relay coordinates](../pitch_logic_intake_relay/README.md)
give the sites of these samples. The next live front comes from
the selected Boolean function of the register. This program uses
a fixed clock without the relay's affine receive constraint.

## What is programmable

A gate consists of a live slot and a delivery slot. The live
slot is the [writable stop card](../pitch_logic_intake_delay/README.md).
It captures the last data lamp and the updated phase. In the
delivery slot the first 48 operations are all 2. Only the final
six operations depend on a four-bit truth table g. Each pair of
slots implements the map

    (b, q) ↦ (g(b, q), b XOR q).

Bits of g are indexed by 2b + q, starting at the low end. Three
gates form one compiled instruction. A 384-byte table of
certificates gives a triple of gates for every instruction, and
Lean checks each triple on all four inputs. Two gates realize
only 144 of the 256 updates. Lean verifies the concrete obstruction
(b,q) ↦ (b AND q, 0) for this instruction set.

For example, NAND while retaining the rear compiles to 5, 5, 11.
Swapping the bits compiles to 3, 5, 5. Starting from a = 1 and c = 0,
the first three registers of this two-instruction program are
01, 11, 11. Setting only the first data lamp to one gives 01, 01, 10.

## Causal check

In the comparison run, replace just the source lamp at instruction
j by v. Its register originally held (b, q). The new trajectory has

    R'(j+1) = U(j)(v, q)
    R'(j+1+n+1) = U(j+1+n)(R'(j+1+n))

For every n ≥ 0 the front, rear and NAND of R'(j+1+n) are read
10,678 + 12,636n ticks after the edited lamp. Its source lamp is
read 12,636(n+1) ticks after the edit. All these readings are
ordinary Rule 30 cells at the sites in the table. The same storage
invariant holds after the edit, so a later instruction can be
tested in the same way.

The two-bit register remains bounded. The theorem proves
composition and physical control of successive computations.
It leaves unbounded storage, autonomous program selection and
stationary detection open.

## Proof and replay

- [ALU](../../../Rule30/DrumPitchLogicIntakeALU.lean) checks the 16 deliveries
  and the raw single-lamp contact.
- [ALUCompiler](../../../Rule30/DrumPitchLogicIntakeALUCompiler.lean) checks
  the full compiler and the two-gate obstruction.
- [ALUOrbit](../../../Rule30/DrumPitchLogicIntakeALUOrbit.lean) proves
  iteration, independent initialization and continued writeability.
- [ALUWire](../../../Rule30/DrumPitchLogicIntakeALUWire.lean) gives all slot
  equations and the physical effect on the complete suffix.
- [ALULiteral](../../../Rule30/DrumPitchLogicIntakeALULiteral.lean) states
  ALU.literal and ALU.repeating on the original row.

```sh
make orbit_fast preload_fast
python -m research drum_pitch_logic_intake_alu
python -m research drum_pitch_logic_intake_alu --input 10 --write 0 1
python -m research drum_pitch_logic_intake_alu --all
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_alu.py -v
```

The replay checks commands and register packets, including hidden
delivery packets, every front and rear, NAND on live gates, both
lamp streams and all interior pins. The exhaustive command replays
each of the 256 updates on each of the four raw input assignments.
The default program uses NAND then swap. Diagnostic writes are
indexed by instruction and take effect after sampling the source lamp.
