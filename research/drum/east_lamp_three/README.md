# A three-bit register with a conditional write

Set three ordinary cells at **+1, +56 and +78** to A, B and C. All
other initial cells are common to the eight inputs. The western stock
is ultimately periodic and repeats the same 13-tick command. The east
from +698 is arbitrary. On every ordinary orbit the moving register
preserves the address A, toggles the addressed data bit and keeps the
other bit intact. Two slots restore all three bits.

| A | Next B | Next C |
|---|---|---|
| 0 | B | NOT C |
| 1 | NOT B | C |

This is a separate construction from [Lamp Gate](../east_lamp_gate/README.md).
The selector occupies one of the three bits. It is visible on a Pitch
lamp. The ports are part of the evolving eastern packet, with no claim
that this particular lamp causes their writes. A growing queue and
transmission from these three bits back to a sequence of Pitch input
pins remain open.

## Observations

For slot j use tick T = 2925 + 1170j and origin X = −1362 − 540j.

| Tick | Site | Observation |
|---|---|---|
| T | X + 17 | A |
| T | X + 655 | B |
| T | X + 521 | C |
| T + 1 | X + 516 | NOT C for A = 0, otherwise B OR C |
| T + 47 | X − 7 | A at the Pitch lamp of block 76 + 30j |
| T + 52 | X + 493 | NAND(A,B) |
| T + 1170 | X − 540 | Beginning of the restored 660-cell packet |

The readings in the first eleven ticks include a physical cell for
**each of the 256 Boolean functions of A, B and C**. Each function has
one fixed pair of offsets for all slots, inputs and tails.
`drum_east_lamp_three.taps()[g]` gives the tick and site offsets from
(T,X) for the function whose output is bit A + 2B + 4C of g. These
cells are passive observations. Only the two write ports above have
a replacement theorem.

## Independent port test

In a separate orbit replace the early port by W and the late port by V.
The early change leaves the late port reading unchanged. The next
complete packet carries (0,B,W) for A = 0 and (1,V,C) for A = 1.
Both values at both ports have been checked for all eight inputs.
The entire unread western stock is preserved, so subsequent slots can
continue normally or receive further diagnostic writes.

The [checks](../../../Rule30/DrumEastLampThreeCheck.lean) validate exact prefix
bounds. [Step](../../../Rule30/DrumEastLampThreeStep.lean) handles both edits.
[Live](../../../Rule30/DrumEastLampThreeLive.lean) proves induction and the common
western background. [Three](../../../Rule30/DrumEastLampThree.lean) provides the
physical observations, `generated`, `allFunctions` and `diagnostic`.

The replay checks every command, every stored packet, both ports and the
selector lamp. It also checks all truth tables in every unedited slot.
The optional edits are pairs in the order V,W.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_three 100 --slots 4
python -m research drum_east_lamp_three 100 --slots 4 --writes 00 11
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
lake build Rule30.DrumEastLampThree
PYTHONPATH=. python scripts/drum_east_lamp_register.py | cmp - Rule30/DrumEastLampThreeTable.lean
```
