# Data behind the same pulse

A Rule 30 signal can carry a bit beyond the usual pulse word. In both
cases the first departure from the clock has the same phase, the same
date and the same 33 leading cells. Cell 33, counting from zero, holds
the generated bit. Several receivers use it in different ways.

* One recovers the register and sends it through another copy of the
  same circuit indefinitely.
* One combines the bit with two digits of an independently generated
  count. The count can be arbitrarily large.
* A [two-bit register](SUBTRACT.md) decrements indefinitely until a
  single delayed request supplies a conditional operation.

These receivers work without interventions. Changing that one cell is a
separate diagnostic to check which cell controls the result.

## Repeated recovery

The input is the [first requested record](FORK.md). Let `k` be the first
requested index. At pass `n`, the following formulas give the tick and
physical site of the data cell.

```text
t = 14264 + 9180*k + 3845*n
i = t - 3228 - 5111*n
```

At tick `t`, sites `i-33` through `i-1` encode `0x1e92b8c32` with the
least significant bit on the left. This includes the entire 20-cell low
pulse and another 13 common cells. Site `i` holds the selected bit. The
next receiver produces a low pulse after 1,407 ticks on one and a high
pulse after 1,419 ticks on zero. After 3,845 ticks both branches have a
fresh copy of the same 33-cell word with the bit 1,266 sites farther west.

The period of the common western supply is 173,774 cells. If no request
arrives the port clocks remain undisturbed for all time. Changing the
bit at any pass alters every later copy without changing those dates.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake 01 10 --count 5
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake 01 10 --count 5 --flip 2
```

Both runs have the same pulse at tick 31,134. The raw data cell is at
site 17,684. The diagnostic changes that cell after sampling it. The
next copy reads one at tick 34,979 instead of zero.

## A gate on two count digits

Run `n` [XOR instructions](FORK.md) before the common pulse. Let `d` be
the final register. The count `c` starts at `270*k` and increases once
per XOR whose incoming register is zero. The payload and count can
vary independently. For any target number `N`, use index `N/270` and
a 269-instruction program with exactly `N%270` incoming zeroes. Its last
operand alone chooses the final register. The western receiver cells
depend only on the program length.

Use moving ray coordinates here. At tick `s`, ray `r` is physical site
`r+s`. Put `T = 14264+4097*n`, `j = -3530-5511*n`, and
`D = T+229+68*floor(c/2)`.

| Tick | Ray | Physical result |
|---|---|---|
| T + 34c | j + 269 through j + 301 | Common low pulse and 13 more cells |
| T + 34c | j + 302 | Generated bit d |
| D | j + 5 | Low bit of c |
| D | j + 16 | d AND even(c) |
| D | j − 4 | Low bit of floor(c/2) |
| D + 22 | j − 5 | d AND divisible_by_four(c) |

D is the first departure of the 269-cell receiver's western pair
from its 68-tick clock. This timing retains the full quotient. A
further five cells form the second gate. Two diagnostic runs show
the effects of changing only the payload at the pulse or only the
second count digit at D.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_half 1 0 0001 --audit
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_half 1 0 0001 --flip
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_half 01 11 0000 --flip-digit
```

| Input count | Data | Intervention | Even gate | Modulo-four gate |
|---:|---:|---|---:|---:|
| 4 | 1 | None | 1 | 1 |
| 4 | 1 | Change data to 0 | 0 | 0 |
| 270 | 1 | None | 1 | 0 |
| 270 | 1 | Change second digit to 0 | 1 | 1 |

The replay predicts sample windows from the input to check the
construction. With `--audit` it also checks every earlier clock sample.
The gate itself is a raw Rule 30 cell. These are moving contacts and
do not supply a fixed halt detector. Checking two low digits cannot
separate zero from 4, 8 or larger multiples of four. The receiver
also needs a particular wake, so it does not contradict the
[obstruction for arbitrary pulse continuations](../../../Rule30/LampStopOctaveTimeoutLimit.lean).

## Lean verification

* [Pulse proofs](../../../Rule30/GridRevisitPhaseForkWake.lean),
  [unbounded recovery](../../../Rule30/GridRevisitPhaseForkWakeLoop.lean)
  and [installation](../../../Rule30/GridRevisitPhaseForkWakeInput.lean)
  establish the common prefix, single-cell intervention and repeated
  recovery.
* [Receiver](../../../Rule30/GridRevisitPhaseForkWakeHalf.lean) and
  [clock alignment](../../../Rule30/GridRevisitPhaseForkWakeHalfPort.lean)
  establish the first departure and the gated low digit.
* [Program](../../../Rule30/GridRevisitPhaseForkWakeHalfProgram.lean) and
  [input family](../../../Rule30/GridRevisitPhaseForkWakeHalfInput.lean)
  connect arbitrary XOR programs and all count/bit pairs.
* [Second gate](../../../Rule30/LampStopOctaveWakeZero.lean) and
  [interventions](../../../Rule30/LampStopOctaveWakeZeroEdit.lean) give
  the next digit. [The complete machine](../../../Rule30/GridRevisitPhaseForkWakeHalfGate.lean)
  exposes `contact`, `causal` and `two_digits`.
* [Tests](../../../tests/python/general/test_grid_revisit_phase_fork_wake.py)
  regenerate the certificates and replay the unedited and diagnostic orbits.

## A four-entry table addressed by the running count

A different receiver supplies all 16 Boolean functions of two generated
delay digits. It takes the same low pulse with the same hidden bit
`d`. A 272-cell plate has a 68-tick idle cycle, and the next 32 cells
have a 272-tick cycle. Only these 32 cells encode the chosen four-bit
truth table. The settings are encoded words, so changing one table
entry can change several cells.

Use the same `T`, `c` and `D` as above, now with `j = -3533-5511*n`.
The first departure on ray `j` occurs at `D`. The low 20 cells show
`c % 2` at offset 6 and `d AND even(c)` at offset 19. At `D+42`, ray
`j-32` contains

```text
d AND even(c) AND mask[floor(c/2) mod 4]
```

The bits of `mask` are indexed from the least significant bit. Rule 30
implements the lookup by the elapsed time until contact. Shifting
that time by 68 ticks presents the next of four selector phases. The
16 settings use six distinct cycles and their rotations.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_table 1 0 0001 0x4 --audit
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_table 1 0 0001 0x4 --flip
```

Both runs have count four and address two. The ordinary output is one.
Changing only the wake bit at contact with the 272-cell plate makes
the output zero. The audit checks the actual earlier clock pairs and
selector words. It is optional verification after initialization.

### Recalling two inputs after clearing the register

The three-input program stores A, B and C once each, in disjoint
records. The chosen request is at index `4*k`. All records to its
east eventually return to the common 12,226-cell tail. To the west
of the table every initial cell is zero.

| Operation | Added delay in 34-tick units |
|---|---:|
| Select A at record 4k | 1080k |
| Hold A and then XOR with B | 2 if A is zero |
| Hold A XOR B three times and then clear the register | 4 if A equals B |
| Load C | 1, paid in the fixed nominal date |

The old register has been cleared by the time the machine loads C.
The delay still remembers both earlier contributions. Write
`h = (!A) + 2*(!(A XOR B))`. At tick `55156 + 36720*k + 68*h` the
cell on ray −57960 gives `C AND f(A,B)`. Any function `f` can be
selected by loading a mask in the order below.

| A | B | h | Entry |
|---|---|---:|---|
| 1 | 0 | 0 | f(1,0) |
| 0 | 1 | 1 | f(0,1) |
| 1 | 1 | 2 | f(1,1) |
| 0 | 0 | 3 | f(0,0) |

For example, mask 3 selects XOR and mask 4 selects AND. The initial
plate layout, the earlier arrival, and the output cell all follow
from the same Rule 30 evolution. The construction uses only two bits
of the quotient, so counts separated by eight select the same entry.
There is no proof yet of rewriting the table, reusing its output on
a later pulse or turning this moving contact into a fixed halt event.

* The [receiver](../../../Rule30/GridRevisitPhaseForkWakeTable.lean)
  and [selector](../../../Rule30/GridRevisitPhaseForkWakeTableMask.lean)
  check every clock phase and all 512 choices of mask, address, parity,
  original payload and replacement payload.
* [Installation](../../../Rule30/GridRevisitPhaseForkWakeTableInput.lean)
  covers arbitrary XOR programs and the unbounded count family.
  [The three-input program](../../../Rule30/GridRevisitPhaseForkWakeTableLogic.lean)
  proves the input cells and output formula in `Logic.pins` and
  `Logic.compute`.
* [Tests](../../../tests/python/general/test_grid_revisit_phase_fork_wake_table.py)
  replay all 128 triples and masks plus delayed and edited inputs.
