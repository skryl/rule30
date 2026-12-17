# Reading a cleared accumulator

One Rule 30 row runs two NAND instructions, clears the accumulator,
then uses the information in newly written cells to decide whether
to stop. All 16 Boolean functions of the two earlier inputs are
available. The detector watches **01 at sites 0 and 1 on every tick**.
No operation between ticks is necessary.

## A complete example

    python3 -m research watch_store --recall 8 1 1
    python3 -m research watch_store --recall 8 1 0
    python3 -m research watch_store --recall 8 1 1 --flip
    python3 -m research watch_store '111?01'

In the first run both input bits are 1. The selected operation is AND.
The second run changes the second input. The third changes just site 70
at tick 300 in a separate diagnostic copy of the first run. Both changes
turn a first alarm at tick 626 into permanent silence.

| Tick | Station | Newly written storage |
| --- | --- | --- |
| 0 | Site −5 holds a and site 2 holds 1 | The 15-bit input word is always 0x7735. Sites 17 and above are blank. |
| 100 | Site −5 holds b and site 2 holds NOT a | The word has 115 bits. |
| 200 | Site 2 holds NAND(NOT a, b) | The word has 215 bits. |
| 300 | Site 2 has been cleared to zero | The word has 315 bits. Site 70 holds AND(a,b). |

At tick 300, for each chosen operation, **the four runs agree at
every site through 36**, including the entire left controller. The
only information distinguishing the inputs lies beyond the original
word. The next part of the program runs ordinary four-tick passes,
then the [six/four loop](../program/README.md) for as long as needed.
The number of ordinary passes selects which of the newly written bits
determines the eventual answer. In the AND example there are 55 passes.

## Sixteen results present at once

Number truth tables in hexadecimal, using bit a + 2b for operands a
and b. All sixteen results occupy the indicated sites at tick 300,
independent of the requested operation. Changing only the pass count
selects the report.

| Table | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | A | B | C | D | E | F |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Site | 132 | 126 | 104 | 106 | 169 | 76 | 159 | 42 | 70 | 79 | 197 | 58 | 111 | 187 | 93 | 205 |
| Passes | 173 | 373 | 217 | 107 | 183 | 71 | 165 | 145 | 55 | 293 | 325 | 229 | 125 | 247 | 297 | 233 |

For **every** table and operand pair, the alarm eventually fires
exactly when the selected site is 1. Complement just that cell in a
diagnostic copy and the answer reverses. The proofs include permanent
silence on every negative case and exact first-hit times on positive
ordinary runs. They establish these dependencies on the four encoded
rows and their indicated variants. Other changes to the archive can
also affect the answer.

## A programmable instruction stream

The accumulator also accepts arbitrary finite programs. Use the same
period-155 left background and blank right background as the
[pass controller](../program/README.md). A command uses 100 ticks unless
a test stops the computation. There is an implicit final test.

| Instruction | Action |
| --- | --- |
| `0` or `1` | Site −5 holds the indicated bit at entry. Write its NAND with site 2 back to site 2. |
| `-` | Clear site 2. |
| `?` | Report one tick later if site 2 is 1. Otherwise proceed with site 2 still zero. |

Every silent instruction restores the complete remaining program
and the accumulator invariant. The right word grows by 100 bits per
instruction. Given the number executed, the later right word uniquely
determines the original right word and every instruction consumed,
even after a clear. The Python replay runs a full physical cone and
independently reconstructs the command history.

The initial patch supplies the finite program. We can select and
test results in the growing storage for the two-command example.
How to feed an unbounded succession of such recovered bits into new
commands is still open. This is not a Turing universality proof.

## Lean sources

Import `Rule30.WatchForcing`. The namespace is
`Rule30.Watched.Control.Store`.

| Module | Main statements |
| --- | --- |
| [WatchStore](../../../Rule30/WatchStore.lean) | `apply_instruction` and `report` give exact instruction transitions. |
| [WatchScan](../../../Rule30/WatchScan.lean) | `raw_gate`, `exact_time`, `continuation` and `fixed_left` handle physical operands, checked exits, remaining code and fixed background. |
| [WatchHistory](../../../Rule30/WatchHistory.lean) | `growing` and `recover` give growth and uniqueness of the complete instruction history. |
| [WatchRecall](../../../Rule30/WatchRecall.lean) | `Recall.station`, `cleared`, `finish` and `evaluate` cover the two commands, clear and later decision. |
| [WatchValues](../../../Rule30/WatchValues.lean) | `Recall.simultaneous` locates all sixteen gate outputs in newly occupied cells. |
| [WatchForcing](../../../Rule30/WatchForcing.lean) | `Recall.read_back` proves that the chosen cell controls the ordinary and diagnostic outcomes. |
