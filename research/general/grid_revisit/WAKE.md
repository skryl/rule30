# Data behind the same pulse

A Rule 30 signal can carry a bit beyond the usual pulse word. In both
cases the first departure from the clock has the same phase, the same
date and the same 33 leading cells. Cell 33, counting from zero, holds
the generated bit. Two receivers use it in different ways.

* One recovers the register and sends it through another copy of the
  same circuit indefinitely.
* One combines the bit with two digits of an independently generated
  count. The count can be arbitrarily large.

Both receivers work without interventions. Changing that one cell is a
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
