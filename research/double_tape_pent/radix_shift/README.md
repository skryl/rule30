# Two writes steer the next cyclic tag insertion

`Rule30.DoubleTapePentRadixShiftCompare` imports this batch.
The namespace is `Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift`.

## What runs

A productive turn and an ordinary deletion alternate at the same Holly station.
Each productive appendant is an independent choice among ε, 1, 01 and 11.
Encode it as two bits `uv` by padding on the right with zeros. The starting
word may be any of those four words. The appendants repeat with any positive
period. The station has room for **three bits**, so an occupied second slot
still leaves room for both digits of the next appendant after the first pop.

`domain` supplies one common exterior and a `Simulation` for all four starts
of each such cyclic tag program. `Installed.alarm` locates **all** alarm starts
in both the fixed spatial detector and the time series on one column. Every
empty tape at turn `k` gives a start at `69,537 k + 965`. Empty is absorbing.

## The data path

Let `h` be the head and `j` the pending bit, with zero padding. The station
first generates three complete 19-bit opcodes. Only the first two determine
placement. The productive turn then writes the following triple.

| Old word | New word, padded | After deletion |
| --- | --- | --- |
| ε | 000 | 000 |
| 01 | 100 | 000 |
| 1 | uv0 | v00 |
| 11 | 1uv | uv0 |

The bit `v` is loaded **once**. Its destination depends on `j`. The second
gate uses fixed command 10131 following the usual Tally pulse in place of
9863. It merges incoming states, giving six distinct pairs of results
that identify the needed continuation. Across the four possible appendants
only bit 14 of commands 73 and 230 in the 551-command body varies.
Preparing the physical western row involves inverse evolution, so this
statement concerns command words and the live input sites.

| Turn-relative tick | Column | Value |
| ---: | ---: | --- |
| 60,242 | 4,289 | head command h |
| 61,269 | 3,815 | occupancy command j |
| 63,323 | 2,863 | first literal u |
| 64,348 | 2,402 | X = j OR (h AND u) |
| 65,364 | 1,921 | second literal v |
| 66,389 | 1,460 | Y = h AND (if j then u else v) |
| 68,430 | 518 | Z = h AND j AND v |

`Visit.raw` expresses these relations directly between Rule 30 cells.
`Installed.carry` follows Y and Z through the deletion's command bits and
its first two writes. Both become the actual next head and occupancy
commands. `Carry.next` gives their effect on the next insertion.
`Installed.inputs` allows independent edits of u and v with every later
command untouched. With old word 11, `Installed.intervene` changes the two
writes Y and Z after both literals have passed. The first such change
preserves the value awaiting admission at the second site.

## One installation, four outcomes

Start 11 with appendants (11, ε, 01, ε). On turn 0 independently set Y
and Z at the sites above. No later changes occur. The original values
are 11. The next productive literals are 01 for all four cases.

| YZ | Next productive triple | First alarm turn | Tick |
| --- | --- | ---: | ---: |
| 00 | 000 | 2 | 140,039 |
| 01 | 100 | 4 | 279,113 |
| 10 | 010 | never | — |
| 11 | 101 | 6 | 418,187 |

`Four.next` and `Four.exactReport` prove the placement and complete report
set, including temporal windows crossing one or both edits. This is a
causal experiment. The unedited simulation requires no intervention.

## Reading the same command twice

For independent streams U and V of the same length d, each with a single
zero, let n and m denote their zero positions, starting at zero. Start
from 11 and repeat the program. `Compare.experiment` gives the first alarm.

| Order | First alarm turn |
| --- | ---: |
| n = m | 2n + 2 |
| n < m | 2n + 4 |
| m < n | 2(m+d) + 2 |

Only the third case runs beyond turn 2d. `Compare.placement` checks that
exactly the same literal pair 10 at productive visits m and m+d meets
different occupancy commands. The first contact writes 110, the second
100. More generally, `Schedule.secondLowV` gives the first alarm turn
`2r + 1 + U[r]` for two low V arrivals at m and r, with 11 before m,
10 at m and V high in between. The intervening U bits are arbitrary.

The command stream is prepared from the appendants alone. The head,
occupancy, insertion position, and alarm dates arise during the run.
The width and alternating empty-appendant restriction remain. There is
no claim of unbounded queue growth or universality.

## Raw replay

The Python program prepares a finite causal prefix for the requested
horizon, runs ordinary Rule 30, checks the commands and physical
registers, and compares unedited runs with ordinary list-based CTS.

```sh
make orbit_fast preload_fast
python3 -m research double_tape_pent_radix_shift 10 11 --turns 7 --scan
python3 -m research double_tape_pent_radix_shift 10 11 --turns 7 --scan --flip 0 8
python3 -m research double_tape_pent_radix_shift 10 01 --turns 7 --scan
RADIX_SHIFT_FULL=1 python3 -m unittest discover -s tests -p test_double_tape_pent_radix_shift.py
lake build Rule30.DoubleTapePentRadixShiftCompare
```

The arguments are U and V. `--flip TURN PIN` supports the head at pin 0,
the literals at 3 and 5, and Y and Z at 6 and 8 on productive 11 visits.
The sensor scan includes every tick up to the requested horizon.
