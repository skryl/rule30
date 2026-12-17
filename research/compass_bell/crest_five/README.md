# Five states in thirteen ticks

A 19-cell packet and an adjacent five-cell register are enough for
two permutations. Each instruction takes thirteen ordinary Rule 30
ticks. The register moves six cells west. The high continuation is
unrestricted. There are two installations.

* A finite instruction word feeds a fixed detector testing six zeros
  at sites −14 through −9. This gives a compact stationary implementation
  of the width-five method for Boolean formulas.
* The periodic installation regenerates either instruction forever.
  The state and instruction are observable at a moving location. This
  installation does not have the stationary detector theorem.

These build on [Pivot Port](../crest_pivot_port/README.md). The
[earlier width-five programs](../five/README.md) also support
stationary Boolean formula evaluation.

## The register

At site j the five little-endian words 6, 22, 12, 19 and 11 encode
states a, b, c, d and e. The instruction occupies sites j−19 through j−1.

| Instruction | Packet | Pair sequence | Images of a b c d e |
| --- | --- | --- | --- |
| 0 | 80091 | 0x339833 | b c d e a |
| 1 | 80694 | 0x0e6636 | c a d e b |

The pair sequence gives the two bits on rays j−19 and j−18, packed
low pair first. These pairs are independent of the state throughout
the thirteen updates. At the end of the updates the five sites from
j−6 to j−2 hold the new state. Enumerating the two permutations in
Python gives all 60 even permutations of five letters. The Lean formula
proof directly verifies the identities it uses.

## Stationary computation

Use `Rule30.CompassBellCrestFiveCode` in the namespace
`Rule30.HiddenTile.Difference.Pivot.Five`. The finite installation
for k instructions uses 22929 + 4288k cells between the same fixed
tails as Pivot Port. State c starts at site 854 + 156k. After the
instructions, the low register bit selects the terminal entry in 01.
A one first produces six zeros at tick 5529 + 1033k. A zero leaves
the detector silent forever. A fresh five-cell state substituted at
any boundary controls the remaining computation in a separate
diagnostic run.

For an input bit x, issue 00x0x. The effect is identity for zero and
the first permutation for one. For two subprograms X and Y issue

    1 X 11 Y 001 X 0011 Y 1

This acts as identity when both are true and as the first permutation
otherwise. It is a NAND gate. The proof works for every incoming
state, including the physical states reached before each repeated
subprogram. `Formula.program` uses constants and copies of input bits
as its instructions. With depth h, its length k obeys
3k + 11 ≤ 26·4^h. The backward preparation of the western cells uses
the instruction-dependent pair sequences. Individual initial cells
there may depend on multiple input bits. The formula's value and
intermediate states are never supplied to this preparation.

## Periodic computation

Import `Rule30.CompassBellCrestFiveEffect`. Pick one instruction and
any initial state. The western period is 12238, the patch is 13293
cells long and the east is blank. There is no step limit in the seed.
At tick 13k the instruction occupies −6k−19 through −6k−1 and the
register occupies −6k through −6k+4. Both permutations have order five.
A run started at a returns to a at every tick 65n at its new location.
Flipping the single site −30n+4 then changes the register to b.
The new state stays different at every later reading. The theorem
`Stock.effect` covers arbitrary n and arbitrary elapsed steps.

To regenerate the certificate, start with a packet and register a.
Prepend one western cell by left permutivity so its image after thirteen
moving-frame ticks equals the bit nineteen places east. Repeat until
there are 13288 western cells. The two copies of the overlap agree
on 26 sites. `Stock.checked` verifies the entire packet evolution and
restored western strip for all five register states. Periodicity supplies
the remaining sites. This recurrence requires no further instructions
from an external controller.

## Independent checks

    python -m research compass_bell_crest_five 00101
    python -m research compass_bell_crest_five 00000
    python -m research compass_bell_crest_five 1 --steps 2000 --flip 1510
    python -m unittest tests.python.compass_bell.test_compass_bell_crest_five

The first two runs first report at tick 10694 and remain silent,
respectively. The two-input NAND tests first report at 37552 for
00, 01 and 10. The 11 run reaches the permanent lock. The periodic
checks reconstruct the stock from left permutivity and observe the
actual 24-bit instruction windows for each tested step.

Neither construction supplies an open-ended queue or an alarm for
arbitrary cyclic tag computations.

## Releasing a computed result into the periodic stock

The periodic installation can also receive an arbitrary finite program
first. Its result becomes the actual register of the infinite repetition.
Both period words stay fixed over all programs, program lengths and
assignments. Import `Rule30.CompassBellCrestFiveSwitch`. With k issued
instructions the finite patch uses at most 25530 + 1696k cells.

Starting at tick 13k, the computed formula value appears at site −30n
at tick 13k + 65n for every n. Each intervening thirteen-tick update
performs the first permutation and regenerates its instruction.
`Tail.repeated` proves the recurring reading. It is a moving observation.

At tick 13k + 65n + 39 the result also appears at site −30n−14. The
two possible register words at this point are a and b, differing
precisely there. Flip that one generated site in a separate orbit.
`Tail.switched` proves the opposite value at all subsequent readings
at the original times and places.

The period-12238 row moves 3766 sites west per step up to periodicity.
Every interval of 128 starting positions contains 010. In the backward
preparation, that word allows recovery of the western predecessor
with loss at most 130 sites per tick. The periodic supply continues
after the finite program without a seam change or an external restart.

    python -m research compass_bell_crest_five 00101 --release --steps 1000
    python -m research compass_bell_crest_five 00101 --release --steps 1000 --flip 753

The ordinary run ends this replay in d and the diagnostic in c. The
tests also release a two-input NAND for all four assignments.
