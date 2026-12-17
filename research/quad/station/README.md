# A stationary Rule 30 gate reads a fresh site

A single initial row drives a controller with a **272-tick cycle**. A
sample taken at tick 35 influences a cell outside the initial data.
At tick 1088 the new cell and a returned bit enter an AND gate. The
gate sends its complement back to the sampling location. A stationary
27-cell detector checks every tick and first fires at **1123**.

The controller simulates a particular growing word machine. The
simulation and the diagnostic comparisons have Lean proofs. A reduction
from a universal source to this word machine is still open.

## Replay

Run `python3 -m research quad_station` with Python 3.10 or later. The program
constructs enough of the left controller for the requested run, evolves
one packed row continuously and checks the detector at every tick.
It also compares that run with the exact recurrence for the right side.
The separate diagnostic copies never enter the ordinary run.

| Round | Read tick | Sites 1 through 36 before reading | Carrier | Site 26 | Sample | Return |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 35 | `0001091a9` | 1 | 0 | 0 | 1 |
| 1 | 307 | `862cd51a9` | 1 | 1 | 0 | 1 |
| 2 | 579 | `c95e5b1a9` | 1 | 0 | 0 | 1 |
| 3 | 851 | `5bf7d51a9` | 1 | 1 | 0 | 1 |
| 4 | 1123 | `a96f6d1a9` | 1 | 1 | 1 | 0 |
| 5 | 1395 | `ca79bd1d5` | 0 | 1 | 0 | 1 |

The hexadecimal words store site 1 in the low bit. The carrier is a
physical register in sites 1 through 13. A one has the single encoding
4521. Zero allows several encodings. The same controller works with
arbitrary finite data beginning at site 14. The default input is 132,
with no ones beyond site 21.

## What connects the two reads?

Change just site 1 to one at tick 35, after the first read, and let this
copy evolve normally. At tick 1088 the two copies have the same entire
13-cell carrier, encoding one. The ordinary copy has a one at site 26
and the edited copy has a zero. Their 36-cell words are respectively
`a96f6d1a9` and `bacf6d1a9`.

In **each** of these two environments, replacing just sites 3 and 26
by `!old` and `data` gives the following result. The controller reads
`old AND data` at site 1 at tick 1123. Its complement travels from
site −20 to site 0 in steps of ten ticks, starting at tick 1152.
The next visit begins at tick 1360. Changing only site 26 reverses
the output in either environment. Other sites can also differ between
the two histories. The proof does not claim that site 26 is the only
causal path.

## The word machine

At the start of a round, let the natural number `a` hold all sites from
1 rightwards, with site 1 in the low bit. A fixed left neighbor `b`
updates this half-row by

```text
((a << 1) | b) XOR (a | (a >> 1))
```

Use successive low bits of `0x7e017fff5` for 35 such updates. The low
bit of the resulting word is the sample. For the next step, put 34 bits
of `0x4fc51f84` below the word and perform ten right-moving updates.
Each right-moving update replaces a word `x` by
`x XOR ((x >> 1) OR (x >> 2))`. Put 14 bits of `0x3204` below the
result and do seventeen more. Finally do 21 hops. Each hop uses ten
fixed-neighbor updates with the low bits of 509, then shifts the
result right once. All these steps describe the physical orbit.
The seed already contains the field that supplies the required bits.

The fixed detector covers sites −25 through 1. Its low 26 bits equal
`0x4fc51f84 >> 8` and its last bit is one. The 26-bit marker appears
exactly 35 ticks into every round for every admissible initial word.
The highest live bit shifts 272 places per round. Two different
admissible source words have different successors.

## Related programmable circuits

A second construction places a list of four-way branches between the
same 35-tick read and the flight back. Each branch receives one of
four states in a 22-cell register. Two physical sites determine its
value. Eight packet primitives suffice for all 256 transformations in
at most eight commands. The reader can test a different integer
polynomial in each state. Its signed unary inputs determine the
arrival time. The program uses copies and permutations to form
products. It never evaluates the polynomial while assembling the row.

A zero test can preserve the entire two-bit state or choose any function
of that state. A nonzero result selects a common fallback. Two arrivals
use the identical terminal word, separated in time by one twelve-tick
beat. Their different outputs show why the timing matters. A second
two-bit input, the receiver key, toggles two adjacent sites in a
142-cell window. For one arrival type all four keys produce different
output registers. The continuation and the positive-speed return
flight remain valid for every choice of the two sites.

The compact example above uses a short connector from the register to
the return flight. Only this compact example has the 272-tick clock
and 27-cell detector. Each longer circuit has its own duration and
fixed left background. Its polynomial operands and keys repeat.
Growing, independently writable operands for a universal program
remain an open task.

## Lean entry points

All names below are in `Rule30.Quad`.

| File | Result |
| --- | --- |
| [Machine](../../../Rule30/Quad/Machine.lean) | `Compact.simulation`, `encoded`, `correct`, `timed`, `first_report` |
| [Growth](../../../Rule30/Quad/Growth.lean) | `Compact.grows` and `injective` |
| [Alarm](../../../Rule30/Quad/Alarm.lean) | `Compact.phase_iff` and `reports` at every tick |
| [Fresh](../../../Rule30/Quad/Fresh.lean) | `Fresh.one_change`, `loaded` and `fresh` |
| [Relay](../../../Rule30/Quad/Relay.lean) | `Fresh.gate`, `rewrite` and `autonomous` |
| [Seed](../../../Rule30/Quad/Seed.lean) | `Station.every`, `gate_ok` and `inputs` for all sixteen initial two-input functions |
| [Feedback](../../../Rule30/Quad/Feedback.lean) | `Station.port` and `delivered` for an arbitrary intermediate branch |
| [Branch](../../../Rule30/Quad/Branch.lean) | `Poly.timing`, `result` and `uniform_layout` |
| [Compiler](../../../Rule30/Quad/Compiler.lean) | `correct`, `uniform` and `compiled` for all 256 maps |
