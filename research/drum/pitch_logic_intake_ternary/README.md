# Programmable three-input writeback

Set **+15, +54 and +92** to a, c and d in an initial Rule 30 row. Choose
any Boolean function f of these three bits and a rear bit b. The
ordinary orbit puts **f(a,c,d) at site −8,065 at tick 17,489**, with
b at −8,062. Both are inputs to the next programmable slot on that
same orbit. No site is edited after initialization.

The function selects a western program before the inputs are chosen.
All eight assignments use the same remaining initial cells. The
continuation from +8,581 east is arbitrary. An ultimately periodic
following program gives an ultimately periodic west.

| Event | Tick | Front site | Front | Rear site | Rear |
|---|---:|---:|---|---:|---|
| First card | 485 | −217 | a | −214 | 0 |
| Second card | 4,697 | −2,161 | c | −2,158 | a |
| Four-state label | 15,929 | −7,345 | high label bit | −7,342 | low label bit |
| Chosen gate | 17,489 | −8,065 | f(a,c,d) | −8,062 | b |
| First subsequent write | 19,049 | −8,785 | next high bit | −8,782 | next low bit |

The final two rows use register size 2. The NAND of the active pair
is visible two sites to the right of its rear. The following program
can use any sequence of [two-bit updates](../pitch_logic/README.md).
More generally, the caller may choose any two-bit state for each gate
outcome and any register size R ≥ 2. Its slot j begins at block
408 + 20R(j + 1). Block k has tick 17 + 39k and front site −1 − 18k.

The [earlier three-input readouts](../pitch_logic_intake_triple/README.md)
select one time or site per truth table. This construction changes
the western program instead and always writes to the same two sites
at the same date. It implements any one ternary function with a choice
of two output states. The [full adder](../pitch_logic_intake_adder/README.md)
separately writes any pair of symmetric functions together.

## How 23 suffixes cover all gates

The first 522 commands perform the same two receipts as the three-card
program. A shared 657-command quiet transfer retains eight distinct
335-cell packets. At tick 15,327 these begin at site −7,081. Each
packet leaves enough room for 45 more commands at seven cells each and
a standard 20-cell entry packet.

A suffix of those 45 commands groups the eight histories into four
labels. A four-bit table on the labels then gives the desired answer.
The table uses bit 4a + 2c + d of the requested eight-bit truth table.
A branch and its four-bit table are stored in nine bits. All 23 branches
take the same time, keep the intervening pins and sampled lamps low and
launch the standard register.

For this scheme **23 is minimal**. Count the functions having three,
four or five true assignments and identify complements. There are
56 + 35 = 91 pairs. A fixed four-label encoding can represent at most
four such pairs by taking unions of its label classes.

| Class sizes | Pairs covered with weight 3 or 5 | Pairs covered with weight 4 |
|---|---:|---:|
| 1, 1, 1, 5 | 1 | 0 |
| 1, 1, 2, 4 | 2 | 1 |
| 1, 1, 3, 3 | 2 | 2 |
| 1, 2, 2, 3 | 3 | 1 |
| 2, 2, 2, 2 | 0 | 3 |

With fewer than four nonempty classes one can refine to four and keep
every representable function. The count forces at least 23 encodings.
This bound concerns the number of four-label encodings in this scheme.
It says nothing about the shortest possible Rule 30 transfer.

## Proof and replay

The proofs are under `Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake`.

- [Window.append](../../../Rule30/DrumPitchLogicIntakeSplit.lean) joins a shared
  computation to a suffix using the necessary number of low cells.
- [Ternary.shared](../../../Rule30/DrumPitchLogicIntakeTernaryStart.lean) checks
  the initial transfer once for each of the eight histories.
- [Ternary.certified and Ternary.covers](../../../Rule30/DrumPitchLogicIntakeTernaryTable.lean)
  verify all 23 suffixes and every requested Boolean function.
- [Ternary.literal](../../../Rule30/DrumPitchLogicIntakeTernary.lean) gives the
  physical sites on one orbit. `Ternary.stored` and `Ternary.observe`
  retain the caller's complete command stream and prove the state and
  signals of each subsequent slot.

```sh
make orbit_fast preload_fast
python -m research drum_pitch_logic_intake_ternary
python -m research drum_pitch_logic_intake_ternary --table 0xe8 --backend scalar
python -m research drum_pitch_logic_intake_ternary --all
python -m unittest discover -s tests -p test_drum_pitch_logic_intake_ternary.py -v
```

The default example chooses c when a is true and d otherwise. The
next slot writes NAND with the rear set to 1, so the newly written
front bit is the complement of the gate value. The exhaustive command
checks all 256 gates on all eight inputs, including the 335-cell
intermediate packets, the label, the gate write and the following
NAND update. A single inverse scan prepares the west for each program.
The Python backend independently prepares it one command at a time.
