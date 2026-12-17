# An address calculation on the eight-rule Track program

One fixed choice `P=10110` can evaluate **any supplied finite
truth table**. Its actual cyclic tag execution either exhausts
or reaches a recurrent live input. On the same Rule 30 orbit
a fixed two-site alarm reports exactly the exhausting case.
The data-dependent step is an address calculation by variable
length appends.

[Finite table theorem](../../../Rule30/CopperGuardAtlasTable.lean) ·
[Simulation](../../../Rule30/CopperGuardAtlasSimulation.lean) ·
[Physical contacts](../../../Rule30/CopperGuardAtlasRead.lean)

## How the address moves

Track replaces each high letter by `10110` and each low by `0`
on the selected substitution lanes. A high adds four cells.
Two copies therefore displace all later data by eight cells.

The input provides the assignment low bit first. Bit i supplies
2^i votes, each in two copies. The table comes after the votes,
in descending address order. Every table entry occupies eight
expanded cells. An accepting entry starts low. A rejecting entry
starts high. Both encodings have one high before expansion.

| Input record | Expanded record | Branch |
|---|---|---|
| `0100` | `01011000` | Accept |
| `1000` | `10110000` | Reject |

A second set of votes after the table uses the complemented
literals. The total expanded length is therefore constant.
So is the raw command rank at the decisive read. An address
of k moves the table by exactly k records, bringing entry k to
the retained position. This selection works for every assignment
and every table. The program uses the same eight appendants
throughout.

## What is physical

The table and the assignment supply the patch. The installation
uses the [four-state outlet](../duet/README.md) and the
[Track start convention](../track/README.md). The full
moving parse holds from the first tick, including the actual
expanded word, generated head, and recurrent or empty tape.

A separate three-state program checks one clause per table row
on copies of the input literals. It receives the whole table,
with no separately supplied answer. Every clause boundary is
observable. The generated CTS head at the chosen rank equals
the predicate. Its raw tap and the later incoming front carry
the complement. A launch edit erases the correct parse and
reverses the later sample. A separate edit at the crossing
silences the alarm. Neither edit occurs on the autonomous run.

The fixed detector never follows a tap and does no computation
on the assignment or the table. The proof of the simulation
uses moving coordinates. The contact opportunity and the size
of the table are known at installation. Both the table and the
independent check grow exponentially with arity. This is a
finite lookup method. An unbounded sequence of dependent reads
with no preselected final rank remains open.

## Replay and audit

Build `Rule30.CopperGuardAtlasEdit`. Run
`python3 -m unittest discover -s tests -p 'test_copper_guard_atlas.py'`.
The source tests enumerate all sixteen two-input functions with
shorter padding. The full-width XOR examples below were also
replayed through raw tag commands and a separate AVX-512 Duet
light cone. The entire combined installation is checked in Lean.

| Assignment | Expanded tape ready | Decisive raw rank | First empty or next return | Outlet |
|---|---:|---:|---:|---|
| `10` | 9,825,960 | 13,102,668 | Empty at 13,102,760 | `00001` |
| `11` | 9,825,960 | 13,102,668 | Return at 13,102,976 | `00110` |

The counts in the table are cyclic tag commands. Physical Rule
30 tick counts are much larger.
