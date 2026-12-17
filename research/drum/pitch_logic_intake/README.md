# Two independent inputs cross successive cards

Two cells on the initial Rule 30 row now supply two separate receipts
on the [nine-way controller](../pitch_logic_nine/README.md). Call the bits
at **+15** and **+54** a and c. The first card consumes a, stores it in
the rear lane, and clears the front. The second card receives c while
retaining a. With the second toggle on, the next rear cell is a XOR c.

All four assignments share their entire west and every other initial
cell. The east from +2,533 onward is arbitrary. No cell is edited
after initialization.

| Initial (a,c) | First card (front,rear) | Second card | Following pair |
|---|---|---|---|
| 00 | 00 | 00 | 00 |
| 01 | 00 | 10 | 01 |
| 10 | 10 | 01 | 01 |
| 11 | 10 | 11 | 00 |

## Where to look

Start the 39-tick block clock at tick 17. The pin at block k is
the site −1−18k. The rear cell is three sites to its east.

| Event | Tick | Site | Reading |
|---|---:|---:|---|
| Eastern input contact | 13 | +9 | a |
| First card, block 12 | 485 | −217 | a |
| Second card, block 120 | 4,697 | −2,161 | c |
| Rear lane on the second card | 4,697 | −2,158 | a |
| Rear lane on block 174 with the second toggle on | 6,803 | −3,130 | a XOR c |

The first card is `choose`, toggle on, side zero. The next card can be
any of the 36 cards. The law in the final row only requires its toggle
to be on. The device keeps all subsequent western commands and restores
the ordinary input interface.

There is a 54-block quiet interval between the cards. From blocks 66
through 119 the pin stays low. Both data and report taps in each
six-block group stay low as well. The second bit has to reach the
register from far to its east. At tick 2,574 the command boundary is
at −1,195. Holding a fixed and changing c leaves every site west of
the following first difference unchanged.

| a | Offset from boundary | Absolute site | Value |
|---|---:|---:|---|
| 0 | 538 | −657 | NOT c |
| 1 | 551 | −644 | c |

The proof checks all four cases for the same 162 commands in that
quiet interval. It starts with a known 2,540-cell eastern prefix.
Each 13-tick command consumes 19 western cells, so the elementary
light-cone bound costs at most seven known eastern cells per turn.
There are 198 commands up to the end of card one and 162 during the
quiet interval. The remaining width is 2,540 − 7 × 360 = 20, exactly
the register input width.

## Sixteen functions in sixteen ticks

The quiet interval only constrains the designated pins and lamps.
Elsewhere the two bits have already met. **One fixed cell realizes
all 16 Boolean functions of a and c in 16 consecutive ticks.** A
strip of 16 cells on one earlier row gives the same functions in
a different order. Both readings hold for every later card program
and every allowed eastern continuation.

| Readout | Consecutive truth tables |
|---|---|
| Site −1,194 at ticks 3,516 through 3,531 | `cb7a219f06d5384e` |
| Tick 3,465 at sites −1,128 through −1,113 | `1fd62b3784ce59a0` |

Each hexadecimal digit gives one table. Starting at its low bit,
the four entries correspond to (a,c) = 00, 01, 10, 11. For example,
the fixed cell reads NAND at tick 3,518 (digit 7), XOR at 3,525
(digit 6) and AND at 3,529 (digit 8). These are raw observations
of the same orbit. The following construction computes its outputs
from the arrivals at the door. Whether the earlier strip or column
can directly drive another door remains open.

## Programmable writeback from the two arrivals

The same 360-command prefix can feed the [two-bit
controller](../pitch_logic/README.md) in place of the second nine-way
card. With size 2, choose **any two Boolean functions** f and g
by the western commands. All four assignments share the same west.
The first receipt and the readings at tick 4,697 stay as above.
At tick 6,257 the next slot sees the following actual cells.

| Site | Reading |
|---:|---|
| −2,881 | f(a,c) |
| −2,878 | g(a,c) |
| −2,876 | NAND of those two outputs |

These cells are already in place for the next slot. For example,
the half adder writes XOR and AND, then a further NAND update can
use both. This works for every sequence of two-bit updates with
the register size fixed. The proof of the displayed coordinates
uses a repeating program, so it also gives an ultimately periodic
west.

## A reusable eastern contact

The first twelve blocks implement a separate, repeatable operation.
The initial register holds (0,q). One western command guarantees
22 cells starting at the new boundary. The very next cell supplies
a bit b. The remaining 35 commands deliver (b,q), independently of
all cells farther east. The six-block data and report taps and all
twelve pins stay quiet during pickup.

The repeated program alternates this operation with a full 54-block
card. Each cycle lasts 2,574 ticks and shifts 1,188 sites west.
Contact j is at tick 13+2,574j and site 9−1,188j. The ordinary row
uses whatever bit is physically there. A separate diagnostic can
invert that cell to check that the new front changes and the rear
is preserved.

A reusable contact alone does not give independently programmable
later bits. In the 36-card test, all four inputs gave the same next
contact on the two tested right continuations. The two-input result
uses the longer quiet interval to admit an independent second bit.
An unbounded stream of independent arrivals and a growing physical
return line remain open.

## Verification

The Lean namespace is `Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake`.

- [Intake](../../../Rule30/DrumPitchLogicIntake.lean) proves `pickup`,
  `replace` and `selected`. [Nine](../../../Rule30/DrumPitchLogicIntakeNine.lean)
  proves the recurrent interface in `Stored.next`, the port diagnostic
  in `Stored.write` and the physical sampling law in `observe`.
- [Window](../../../Rule30/DrumPitchLogicIntakeWindow.lean) proves the finite
  checker sound. [PairTable](../../../Rule30/DrumPitchLogicIntakePairTable.lean)
  checks the common commands, the first differing cell and all four
  decodings with the Lean kernel.
- [Pair](../../../Rule30/DrumPitchLogicIntakePair.lean) gives `inputs`, `only`,
  `separation`, `firstCard`, `transfer`, `secondCard`, `parity`,
  `armed` and `periodic`. With a periodic card program the western
  stock is ultimately periodic.
- [Gates](../../../Rule30/DrumPitchLogicIntakeGates.lean) proves
  `Pair.Gates.allTables` from a 692-cell window at tick 3,432.
  The choice of time and site depends only on the desired function.
- [Write](../../../Rule30/DrumPitchLogicIntakeWrite.lean) proves
  `Pair.Write.literal` for a single row with the two initial cells
  set separately and the indefinite update law in `Pair.Write.observe`.
  Both use the same `Pair.Source.transfer` as the nine-way controller.

```sh
make orbit_fast
python -m research drum_pitch_logic_intake --input 11
python -m research drum_pitch_logic_intake --input 01 --backend scalar
python -m research drum_pitch_logic_intake --repeat
python -m research drum_pitch_logic_intake --all
python -m research drum_pitch_logic_intake --write --input 10
python -m research drum_pitch_logic_intake --write --all
python -m unittest discover -s tests -p test_drum_pitch_logic_intake.py -v
```

The direct replay measures command windows, register packets, pins,
lamp samples and both receipts on one raw orbit. The tests check all
four pairs with the scalar and Python implementations. The optional
`--all` check runs the repeated contact with each card, each input pair
and each of two eastern continuations.
With `--write --all` the direct check instead covers all 256 two-bit
updates on all four pairs of independent eastern inputs.
