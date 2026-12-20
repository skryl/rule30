# Conditional increment with an unbounded delay

One Rule 30 orbit carries an unbounded natural number and its zero flag.
Every instruction has two independently chosen bits. The current flag
selects one bit, adds it to the number and updates the flag. At no point
does the computer read a time from an external clock.

| Instruction | Count is zero | Count is positive |
|---|---|---|
| 00 | Hold | Hold |
| 01 | Hold | Increment |
| 10 | Increment | Hold |
| 11 | Increment | Increment |

**Scope.** A positive count stays positive. There is no decrement through
one, so this machine cannot yet repeat the branch from positive back to
zero. In particular, its control cannot distinguish two positive numbers.
The zero flag travels alongside the number. This avoids the need to infer
zero from an arbitrary delayed pulse, a stronger task constrained by
[the fixed-port obstruction](../../../Rule30/LampStopOctaveTimeoutLimit.lean).

## Where the computation happens

Number instructions from zero. Write `j = -30691*n` for the moving ray of
instruction `n` and `t = 11826+22950*n` for its nominal tick. Ray `r` at
tick `s` is physical site `r+s`. If the incoming count is `c`, the following
facts all hold on the same orbit.

* At tick `t`, the cell on ray `j` is one precisely for positive counts.
* At tick `t+34*c` the zero case receives a low pulse. The positive case
  receives a high pulse twelve ticks later. The border before the pulse
  follows a periodic clock.
* At tick `t+34*c+500`, one cell on ray `j-675` holds the zero flag `d`.
  This generated value controls the next stages.
* The two operand bits `z,p` appear at **initial** sites `j-18833,j-4058`.
  Each is encoded by a separate region of an instruction. Only the selected
  operand affects the count.
* The next count is `c + (if d then z else p)`. Its pulse carries the new
  flag `d AND NOT z`.

| Stage | Width | Base ticks | Extra 34-tick charge |
|---|---:|---:|---|
| Hold the flag | 5,511 | 4,097 | `d OR p` |
| Invert it | 5,511 | 4,097 | `NOT d` |
| Conditional load of `NOT z` | 13,420 | 10,051 | `d` |
| Hold the result | 5,511 | 4,097 | `NOT (d AND NOT z)` |
| Align the clock | 738 | 540 | 0 |

The four charges sum to two plus the selected operand. The two fixed
charges are included in the 22,950-tick nominal interval. The pulse
therefore carries the complete accumulated count into the next step.
Even when the count pushes one pulse past the next nominal tick, the
proof still applies.

## Input and replay

The first requested [Fork](FORK.md) slot `k` starts the count at `270*k`.
Its payload is fixed to one in the first slot and zero elsewhere. For
any desired initial number `N`, request slot `N/270` using integer
division. A fixed-length prologue of 269 commands adds `N%270` and holds
for the remaining slots. A finite program followed by a common repeated
instruction uses fixed periodic exteriors of 30,691 and 12,226 cells.
Choosing the same repeated instruction for every program keeps both
exteriors independent of all input and program bits.

Build `orbit_fast` with the repository Makefile. The first argument is
the query index. Each following two-bit argument gives the zero and
positive operands in that order.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_fork_counter 0 01 10 01 10
python -m research.general.grid_revisit.grid_revisit_phase_fork_counter 3 01 10 --tail 11 --count 6
python -m research.general.grid_revisit.grid_revisit_phase_fork_counter 0 00 01 --flip 1
```

The last example deliberately flips one live selector after sampling it.
The next tap occurs 34 ticks later and carries the other value. A forced
edit can invalidate the relationship between flag and number. Ordinary
runs use no edits. The replay uses the arithmetic to pick observation
windows and verifies the pulse words in the raw evolution. It is an
external diagnostic. None of these observation windows constitutes a
stationary alarm.

## Proofs

* [Certificates](../../../Rule30/GridRevisitPhaseForkCounterCheck.lean),
  [plates](../../../Rule30/GridRevisitPhaseForkCounter.lean) and
  [stages](../../../Rule30/GridRevisitPhaseForkCounterStage.lean) verify
  the charge stage with open eastern continuations.
* [Step](../../../Rule30/GridRevisitPhaseForkCounterStep.lean) proves the
  update and the raw nominal cell.
* [Input](../../../Rule30/GridRevisitPhaseForkCounterInput.lean) installs
  both operands and establishes the shared backgrounds.
* [Orbit](../../../Rule30/GridRevisitPhaseForkCounterOrbit.lean) proves
  arbitrary inputs and programs, all step counts and unbounded growth.
* [Control](../../../Rule30/GridRevisitPhaseForkCounterControl.lean)
  proves the one-cell diagnostic and perpetual idle borders without a
  query. [Tests](../../../tests/python/general/test_grid_revisit_phase_fork_counter.py)
  regenerate the four certificates and replay the physical cells.
