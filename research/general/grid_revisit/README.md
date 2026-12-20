# A record controls repeated writes at fixed sites

Two ordinary Rule 30 runs differ at **one initial site, −76**.
In the first run a gate toggles a bit to write `RULE 30` at site 1.
At exactly those dates in the second run the gate keeps its input
and writes the complementary bit. Both programs start between identical
period-seven exteriors. Neither running row receives any further input.

A [live signed register](INDIRECT.md) now controls which literal and
opcode reach a fixed station. A separate one-cell probe selects any
enabled entry in the same kind of table.
A [computed address](JUMP.md) selects an independently stored literal
and opcode at a fixed station. The opcode uses the live literal.
If no probe succeeds, the detector remains silent forever.
An [unbounded pulse delay](DELAY.md) writes dot-product parity into
a persistent register. The first report is identified by a fixed
17-cell word at any tick, without a sampling clock.
A [two-bit pulse register](WHEEL.md) computes all 256 two-bit functions
with one fixed schedule. Each result feeds the next instruction on the
same run. An all-time detector tests the final joint state.
An [autonomous parity register](XOR.md) consumes adjacent raw inputs
every 1776 ticks. Changing just one live operand at any visit reverses
whether the fixed detector ever fires.
[Two adjacent inputs](PAIR.md) control one fixed alarm by material
implication. The same gate appears inside the moving register.
A [moving register](FOLD.md) repeatedly updates one raw bit by
OR with a fresh operand 879 sites away. Changing only the register
at any visit can change all subsequent reports and the fixed alarm.
A [fixed alarm](ALARM.md) accepts a program of arbitrary finite length
using two reports computed at the same site and a fresh input. A
single change to the first report can change whether the detector
ever fires. The deadline is determined by program length.
A [period-34 command](PHASE.md) uses a program of arbitrary length
to update two raw cells at fixed sites. It tests word equality and
disjointness at a date determined solely by input length.
A [four-tick patch](PATCH.md) drives an unbounded register in an
initially blank region. The low three cells count down modulo eight.
A [computed report](RECEIVER.md) controls a separate raw register
and a nonlinear write through two selectable routes.
A [growing counter](ODOMETER.md) now adds the last two-bit state and
an arbitrary literal population to an initial count. The arriving
signal selects a different control for the high bit of a three-bit gate.
[After release](ODOMETER.md#what-survives-release), arbitrarily many
input bits stay distinguishable through actual write commands on
the adjacent rays with a bounded delay.
The [editable two-cell register](CELL.md) places its high and low
bits at adjacent sites 6 and 7. Flipping either one after any visit
changes the other site's next result in the alternating program.
The [two-bit population register](QUART.md) returns both operands to
sites 4 and 7. Their combined value controls the next count test.
The [one-bit population register](STATION.md) proves a separate
recurrence in which the previously written bit controls the next
count test. Its finite programs can end in one fixed physical alarm.

## The 16-tick replay

Use the [literal program](../grid_feedback/README.md) with key `0x96`
and arguments `01110`. The first record has 25 zero toggles. The
second changes just the first data toggle. All 25 interleaved switch
toggles are zero on both rows. A common 898-bit suffix supplies the
rest of the program.

At tick T = 141 + 16i for i from 0 through 55, let d be bit i of the
message, starting with the high bit of R, and let a be its complement.

| Run | Sites −1 through 3 at T | Site 2 at T+1 | Site 1 at T+2 |
| --- | --- | --- | --- |
| Toggle | `aaa01` | d | d |
| Hold | `aaa00` | a | a |

Rule 30 computes the switch at site 3. All four other physical
operands agree. Start from any such window and call the switch b.
The one-tick and two-tick outputs are both a XOR b. In the toggle
run, the next write to site 1 at T+4 also uses d. Changing that
one newly written cell in a diagnostic copy reverses the later
output. The [Lean certificate](../../../Rule30/GridRevisitDemo.lean)
checks both complete input cones and the reuse law.

The [search](grid_revisit.py) works offline. On the ray r at time t
read site r+t. Each new ray is the running XOR of the OR of two
known neighboring ray traces, with a freely chosen starting bit.
The search packs times into integers and enumerates common suffixes.
The replay then evolves the entire fixed row by spatial Rule 30
updates. The [tests](../../../tests/python/general/test_grid_revisit.py)
compare the resulting initial row with the kernel witness.

## A clock that links every scheduled output to the next

A second pair of rows uses 1,290 common suffix bits. It has the same
two 25-bit records and the same five-cell windows, with T = 148 + 23i.
The first site-1 result appears at tick 150 and the last at 1,415.

At **every one of the first 55 written results**, start a separate
copy, flip just that result, then run 21 more ticks. Within the five
input cells of the following gate, only site 3 changes. Thus the
gate's selector reverses and so does the output two ticks later.
[Lean](../../../Rule30/GridRevisitLoop.lean) checks all 110 comparisons
across the two runs. Each comparison restarts from the natural orbit.
The proof does not assume several consecutive changes compose.

The [second replay](grid_revisit_loop.py) extracts the common suffix
from the certificate. Use `--search` to find it independently. The
[tests](../../../tests/python/general/test_grid_revisit_loop.py) also
check that the shorter-spacing program fails this stronger test.

## Arbitrarily many writes under a weaker timing condition

The [long record result](../grid_feedback/MEMORY.md) chose one common
switch word to distinguish any given pair of different records. Use
length N = 2^(k+6) − 39. At tick 77 + 2N, site 3 distinguishes the
pair for some such choice. Freeze the entire tape through that last
data slot. The [extension theorem](../../../Rule30/GridRevisitTape.lean)
now fixes one output site, 1 or 2, and which run toggles, before the
requested output word or lower bound on the first date is known.

For **any finite bit string** a further finite common suffix and
selected dates suffice. At every one of those dates the chosen run
toggles its incoming bit into the requested output. The other run
holds its own incoming bit on the same dates. The two incoming bits
can differ here. Arbitrarily large minimum gaps are allowed.

1. A difference on a ray can recur arbitrarily late, since each
   extra ray costs at most a doubling of the eastern
   [return time](../../../Rule30/GridRevisitReturn.lean).
2. To bring that difference back west to sites 2 or 3, set a
   fresh shared bit to open a neighboring OR on one input only.
   Either the next incoming bit already differs, or the next output
   differs one tick later. The [path](../../../Rule30/GridRevisitPath.lean)
   repeats this step while the difference is east of the station.
3. At the station, a final shared bit determines the value of the
   [toggle](../../../Rule30/GridRevisitWrite.lean). The ray of this
   operation contains another difference. Later extensions leave
   the entire operation intact.
4. Give each of the four combinations of site and active input its
   own finite list of target bits. Each visit shortens one list.
   Some list empties. If every combination had an impossible request,
   giving all four such requests at once would contradict this
   [argument](../../../Rule30/GridRevisitSequence.lean).

The proof selects a subsequence of visits. Other writes can occur in
the gaps. The common suffix may depend on both records and the target
word. The fixed 16-tick replay gives one stronger finite example.
A constant-spacing construction on arbitrary inputs, growth without
a precomputed suffix and an intrinsic halt signal remain open.

```sh
python3 -m research.general.grid_revisit.grid_revisit --suffix
python3 -m research.general.grid_revisit.grid_revisit_loop
python3 -m unittest tests.python.general.test_grid_revisit tests.python.general.test_grid_revisit_loop
lake build Rule30.GridRevisitTape Rule30.GridRevisitLoop
```
