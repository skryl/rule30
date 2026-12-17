# A second write at every new address

The [archive](../wave_archive/README.md) has a second use. Each fresh pair
starts at 11, receives a control `c` and its complement, then receives
a NAND result and a datum `b`. A flip of the NAND cell changes the
next read and all later data. The receiver needs the same fourteen
cells at each step. The entire remaining program keeps its phase.

The field is the same one with a period-2661 left tail. An entry word
selects a mode. The incoming bit can be the result of any number of
independently initialized [records](../wave_tape/README.md).

## The two reads

A ray means the site minus the tick. At tick 0 take the first cell of
a fourteen-cell code as site 0. Pack cells in increasing site order,
starting with the low bit. For inputs `cb = 00, 01, 10, 11` the four
codes are `086f`, `386f`, `1dbe`, `32fe` in hexadecimal.

| Tick | Rays | Reading |
| ---: | --- | --- |
| 0 | 0, 4 | NOT c, c |
| 2 | −24, −20 | 1, 1 |
| 5 | 0, 4 | NAND(c,b), b |
| 15 | −24, −20 | NOT c, c |
| 20 | −24, −20 | NAND(c,d), d |

The new datum is `d = b XOR c`. At tick 15 all fourteen cells have
returned in the code for `cd`. At tick 20 the new pair is doing its
own computation. This continues with a displacement of nine physical
sites to the left every 15 ticks. In ordinary evolution `c` is fixed
and the data have period one or two.

## Which cell is used

At tick 5 replace the left and right readings by arbitrary bits L and R.
In a diagnostic copy only these two sites can change. For c = 0, the
next datum is XNOR(L,R), and at tick 20 it is at the right site. For
c = 1, the next datum is L and at tick 20 its complement is at the left
site. This rule includes the ordinary values of L and R. In particular
a single change to L always changes the next selected cell. A change
to R acts only for c = 0. During a diagnostic the unused cell can differ
from its ordinary format. The complete code and the ordinary update rule
are back at tick 30, now carrying the changed data.

```sh
python3 -m research echo_archive 11 01 10
python3 -m research echo_archive 11 01 10 --at 3
python3 -m research echo_archive 11 01 10 --flip
python3 -m unittest discover -s tests -p test_echo_archive.py -v
```

The first argument gives the mode and initial bit. Remaining pairs
are the selector and update of each initialized record. In the first
example the input is 1 and the records toggle it once. At the first
displayed address the new value is 1. At address 3 the early pair is
01 and the late pair is 01. Changing just its late left cell to 1 changes
the subsequent reading at address 4 from 10 to 01. The flag
`--flip` instead edits the first initialized record at tick 23, site −7.

The displayed tick and site are the early reading of each address.
Its preload is thirteen ticks earlier, its late write five ticks later.
The physical sites advance one place to the right per tick along a ray.
The replay constructs one packed initial row and updates that row.

## What grows

Every address uses a new pair of rays. The proof also obtains common
rows of preloads, early writes and late writes for any requested number
of widely spaced addresses. The array has one shared control and one
running bit. Independent data at all these addresses would require
additional storage.

The Lean namespace is
`Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo`.

| Module | Main results |
| --- | --- |
| `EchoPulse` | `Ready.step`, `Ready.all`, `physical` prove the four-state recurrence |
| `EchoEdit` | `Ready.diagnostic`, `Ready.permanent` determine both immediate and subsequent effects |
| `EchoStart` | `In.ready` connects an incoming packet in three instructions |
| `EchoWord` | `fixed_tails`, `normal`, `changed` permit arbitrary initialized prefixes |
| `EchoArchive` | `archive`, `first_flip`, `late_flip` display all three common rows |
