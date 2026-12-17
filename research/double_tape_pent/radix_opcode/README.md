# A generated digit writes the next scan command

The output at tick 65,778, site 1,742 selects an actual 19-bit Holly
command on the following turn. The two choices are 104507 and 366651.
The remaining command tape is identical. Both choices are ordinary
Rule 30 outcomes under one fixed program. The station still holds three
bits and uses 69,537 ticks per turn.

## What is written

The [seven-contact station](../radix_seven/README.md) uses this
first contact in place of its original head read. At the other six
contacts, both timing and meaning are unchanged.

| Tick | Sites | Meaning |
| ---: | ---: | --- |
| 60,476 | 4,162–4,181 | 20-bit writer, value 91016 |
| 60,489 | 4,157–4,175 | 19-bit command, low or high according to the live head |
| 61,800 | 3,578 | Second input |
| 63,126 | 2,966 | Third input |
| 64,452 | 2,354 | Enable the append |
| 65,778 | 1,742 | First output, becomes the following command's high bit |
| 67,104 | 1,130 | Second output, becomes the following second input |
| 68,430 | 518 | Third output, becomes the following third input |

Only the lower 18 bits are supplied to the writer. The packet generates
bit 18 at site 4,175. Lean proves equality of **the entire western row**
strictly left of 4,176 with the canonical installation for the selected
command and all later controls. The acceptance time is 64,248 ticks after
the preceding first output. Clearing or setting just that output forces
the corresponding full command on the next scan.

Both command values protect the same unread continuation. At the
penultimate tick of the command, the second boundary column can differ.
The first boundary column is then high in both cases. Rule 30's central
OR masks the difference in the final step. This allows an intervention
on the command itself, with all other cells unchanged.

## Live instruction sequence

Use the fixed cyclic program ε, 01, ε, 011, 001, 11. Its inputs ε, 1, 01
and 001 have a common program and periodic exteriors. The empty tape
issues only low commands. The other three first issue a high command
on scan 0, 1 or 2 respectively. These are observations at scan times.
The fixed all-tick detector recognizes the empty station.

On initial tape 11 the alarm stays silent forever. For every n = 3 + 12k
the following three successive turns occur.

| Turn | Old tape | Command | Rule word | New tape |
| --- | --- | ---: | --- | --- |
| n | 1 | 366651 | 011 | 011 |
| n + 1 | 011 | 104507 | 001 | 11 |
| n + 2 | 11 | 366651 | 11 | 111 |

The leading digit emitted on turn n + 1 writes the high command that
executes the productive turn n + 2. Compare two single-cell changes to
this same nonhalting orbit.

- Clear site 1,742 at tick 65,778 of turn n + 1. Turn n + 2 now reads 01
  and issues command 104507.
- Leave that digit high and clear just site 4,175 at tick 60,489 of turn
  n + 2. This switches the issued command from 366651 to 104507.

Both suppress the 11 append. Both return 1, then empty. The column traces
coincide from turn n + 3 onward. In both cases the spatial and vertical
detectors start exactly at 69,537 r + 965 for r ≥ n + 4. The proof covers
every intervening tick and windows crossing the edit.

## Contracts and limits

The Lean modules start with `Rule30.DoubleTapePentRadixOpcode`, in
`Rule30.HiddenTile.Holly.Home.Radix.Opcode`.

- The base module proves `restored` and `issued` for the whole lower row.
  `Word` checks the packet paths and the two opcode actions in the kernel.
  `Gate` proves `Active.command`, `.execute` and `.returns`.
- `Turn` and `Run` give `Ready.issued`, `.fresh`, `.link` and `.matched`.
  A replacement at the emitted output always changes exactly that logical
  digit at the next station. A change at the command acts as a head
  replacement for all inputs whose third bit is low. For the other
  inputs the exact table is `Opcode.action`.
- `Queue` proves `Loaded.scan`, `.commands`, `.spatial`, `.vertical` and
  `.heartbeat` on the same `Queue.Fits` domain. All intermediate tapes
  must be empty or end in 1 and have at most three cells.
- `Six` and `Veto` prove `Six.dates`, `.quiet`, `.chain`, `.issued`,
  `.matched` and `.experiment`. The common restart proof is in
  `DoubleTapePentRadixSevenRestart`.

The writer regenerates the high bit of each upcoming head command.
The suffix still fixes the lower 18 bits, the control schedule, and
the original cyclic rule words. Extending this to unbounded independent
storage remains open.

## Raw replay

```sh
RADIX_OPCODE_FULL=1 python3 -m unittest discover -s tests -p test_double_tape_pent_radix_opcode.py
python3 -m research double_tape_pent_radix_opcode 11 8 --scan
python3 -m research double_tape_pent_radix_opcode 11 8 --flip 4 4 --scan
python3 -m research double_tape_pent_radix_opcode 11 8 --flip 5 0 --scan
```

The replay installs the common western row from the rule list alone.
It checks the full remaining finite command prefix at each contact.
Both interventions give their first alarm at tick 487,724. The finite
scans check every complete temporal window and all station returns.
