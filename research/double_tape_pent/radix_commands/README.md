# Three regenerated Holly commands

One fixed installation has three different times for its high command.
Use input `1` and repeat the single appendant `001`. The raw Rule 30
row evolves without edits. It writes `001`, then `01`, then `1` and
repeats. Every turn lasts 69,537 ticks. All three newly written digits
drive full commands in the following turn.

| Turn | Input | Commands in order | High tick within turn | High site | Output |
| ---: | --- | --- | ---: | ---: | --- |
| 3k | 1 | 366651, 104507, 104507 | 60,489 | 4,175 | 001 |
| 3k + 1 | 001 | 104507, 104507, 366651 | 63,141 | 2,951 | 01 |
| 3k + 2 | 01 | 104507, 366651, 104507 | 61,815 | 3,563 | 1 |

The three dates are command windows. The stationary empty-queue alarm
has a separate proof covering every tick of the trajectory. It always
stays quiet on this input.

## Transmission

Each slot uses the [19-bit opcode writer](../radix_opcode/README.md).
A 77-command connector restores the packet for another writer and rotates
the three digits. The connector is identical between the first and second
slots and between the second and third slots. An 84-command path then
presents the append enable at tick 64,452, site 2,354, to the existing
[seven-contact output circuit](../radix_seven/README.md).

| Slot | Output tick | Output site | Next command tick | Next command sites |
| ---: | ---: | ---: | ---: | --- |
| 0 | 65,778 | 1,742 | 60,489 | 4,157–4,175 |
| 1 | 67,104 | 1,130 | 61,815 | 3,545–3,563 |
| 2 | 68,430 | 518 | 63,141 | 2,933–2,951 |

The last cell in each command window equals the corresponding output
64,248 ticks earlier. Every possible triple of output replacements gives
the corresponding triple of full instructions. For the constant program,
at each slot **all cells strictly west of the high cell** agree on every
scan. The initial west does not supply the changing instruction bits.

## Causal tests

Pick any turn k. Its single high output will drive the only high command
on turn k + 1. Compare two independent single-cell changes.

- Clear that output on turn k. All commands on turn k + 1 become low.
  Each strict western row stays identical to its unedited counterpart.
  Both detectors fire exactly at 69,537 r + 965 for r ≥ k + 1.
- Clear the just-generated command bit on turn k + 1. The first empty
  station occurs one return later. The same detector schedule starts at
  r = k + 2.

These statements apply to every k, including arbitrarily late edits.
The proof checks both the spatial alarm and the whole 18,080-tick sensor
test across the edit. General command edits have the full `Opcode.action`
table. The one-high example reaches only entries on which erasing the
high cell removes the corresponding digit.

## Lean contracts

The modules are `Rule30.DoubleTapePentRadixCommands*` in
`Rule30.HiddenTile.Holly.Home.Radix.Commands`.

- `connector_act`, `checked`, `Slot.after`, `Slot.next` and `Slot.take`
  give the physical paths and their behavior under command edits.
- `Round.scan` checks the three full commands and their remaining rows.
  `Ready.relay`, `Ready.written` and `Ready.branch` connect every output,
  including replacements, to the following commands.
- `Loaded.generated`, `Loaded.scan`, `Loaded.spatial` and `Loaded.vertical`
  apply to cyclic programs on the ordinary `Queue.Fits` domain.
- `Rotation.Live.dates`, `.writer`, `.identical` and `.high` give the
  variable contact dates and fixed western rows. `.sameWest`, `.veto`
  and `Rotation.experiment` prove the intervention results.

The storage bound is three digits. Every source tape must be empty or
end in 1. The writer, slot geometry and appendant stream remain fixed.
Arbitrarily many turns are possible within this finite domain.

## Raw replay

```sh
RADIX_COMMANDS_FULL=1 python3 -m unittest discover -s tests -p test_double_tape_pent_radix_commands.py
python3 -m research double_tape_pent_radix_commands 1 5 --scan
python3 -m research double_tape_pent_radix_commands 1 5 --scan --flip 0 6
python3 -m research double_tape_pent_radix_commands 1 5 --scan --flip 1 2
```

The replay samples the entire remaining installed prefix at each writer.
The full tests exercise all three high dates, all eight replacement
words, every direct single-command edit on every input and the six-rule
example through 556,296 ticks.
