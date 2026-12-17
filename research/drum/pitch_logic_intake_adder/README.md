# A three-site full adder with register writeback

On a single ordinary Rule 30 orbit, set the initial bits at **+15, +54
and +92** to a, c and d. At tick **14,525** the input lanes of a
[two-bit register](../pitch_logic/README.md) hold their binary sum. In that
same orbit the register reads the sum, runs a chosen update and passes
both outputs on to its next slot.

All eight assignments use the same western program and the same
remaining initial cells. The continuation from +7,825 east is arbitrary.
There are no interventions after initialization.

| Event | Tick | Front site | Front | Rear site | Rear |
|---|---:|---:|---|---:|---|
| First card | 485 | −217 | a | −214 | 0 |
| Second card | 4,697 | −2,161 | c | −2,158 | a |
| Full adder | 14,525 | −6,697 | carry | −6,694 | sum |
| First write, size 2 | 16,085 | −7,417 | f(n) | −7,414 | g(n) |

Here n = a + c + d as an integer. The carry is majority, the low sum
bit is parity, and twice the carry plus the sum bit equals n. The NAND
of both bits appears at −6,692 at the adder tick. The NAND of the next
pair appears at −7,412 at the first write.

## What can be programmed

Any two symmetric Boolean functions of the three inputs can be written
together. Each is specified by its four values at n = 0, 1, 2, 3. There
are 16 choices for each output and 256 choices of the pair. For example,
write 1 on the front when exactly one input was high and 1 on the rear
when all three agreed.

```python
from research.drum.pitch_logic.drum_pitch_logic import NAND
from research.drum.pitch_logic_intake_adder.drum_pitch_logic_intake_adder import replay, select

update = select(0b0010, 0b1001)
backend, registers = replay(2, (update, NAND), 0b101)
assert registers == [2, 0, 2]
```

The list records the full-adder result, the first write and the NAND
write. Each integer encodes the actual front and rear readings as
2 × front + rear. The adder has already merged all assignments of
equal weight by the time this register starts. It therefore loses the
order of the three inputs.

## How it works

The first 522 commands are shared with the
[three-receipt program](../pitch_logic_intake_triple/README.md). They
contain two complete nine-way cards. At tick 6,786 the second card
has returned a standard packet with rear bit a XOR c. The data farther
east still depend on the individual values of a, c and d. In particular
the histories 00 and 11 have the same XOR but require different carries.

The adder uses its own 594-command transfer after that date. The search
kept the histories 00 and 11 distinct, allowed 01 and 10 to merge, and
brought the effect of d toward the command boundary. The final commands
collect all eight histories into four standard packets according to
their population count. This transfer takes the place of the third
receipt in the other program. Its 198 blocks keep every pin low and both
lamp samples low in each six-block group.

The packet begins at −7 and has width 7,832. The 1,116 commands through
the adder consume seven protected cells each, leaving exactly 20 cells
for the register. For size R ≥ 2, later slots begin at blocks
372 + 20Rj, with j starting at zero. Block k has front site −1 − 18k at
tick 17 + 39k and rear site three cells farther east. A periodic or
ultimately periodic register program admits an ultimately periodic west.

## Proof and independent replay

The namespace is `Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake`.

- [Fold](../../../Rule30/DrumPitchLogicIntakeFold.lean) accepts a checked
  decoder after the same two receipts. `Fold.transfer` proves silence,
  the standard packet and the remaining control stream. `Fold.observe`
  gives the register and all its monitored signals at every later slot.
- [AdderTable](../../../Rule30/DrumPitchLogicIntakeAdderTable.lean) checks the
  594 commands, all eight transitions and the arithmetic identity.
- [Adder](../../../Rule30/DrumPitchLogicIntakeAdder.lean) instantiates the decoder.
  `Adder.read` handles arbitrary later programs. `Adder.literal` gives
  one common initial row and all eight assignments for any two chosen
  symmetric functions and any eastern continuation.

```sh
make orbit_fast
python -m research drum_pitch_logic_intake_adder
python -m research drum_pitch_logic_intake_adder --backend python
python -m research drum_pitch_logic_intake_adder --all
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_adder.py -v
```

The replay reads each original input, both early receipts, command
windows, protected packets and all monitored pin and lamp values. It
then reads the incoming packet and physical lanes at every following
slot. The optional exhaustive run checks all 256 choices on all eight
assignments.
