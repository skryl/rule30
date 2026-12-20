# A programmable two-bit register in pulse timing

Two independently retained bits can be swapped, copied, toggled,
used together as a control, or replaced by **any of 256 two-bit maps**.
Every such operation takes exactly 21,176 ticks and moves the physical
register 7,480 sites west. At the next operation, the register and
the rest of the program have the same interface again.

The two bits are encoded by the phase and the delay of one pulse. They
are visible to later Rule 30 instructions on the same orbit. No reader
intervenes. An arbitrary finite program can end in a fixed detector
which fires if and only if the final state is 1.

## The live state

Start at physical site `j` and time `t`. At local tick `r` inspect the
two cells beginning at `j+r`. Until the pulse, their effective pair
`(a,a OR b)` follows the period-34 clock starting at phase 30. The
first departure must also carry the appropriate complete pulse word.

| State | Bits | First departure | Pulse word |
|---|---|---|---|
| 0 | 00 | 0 | high |
| 1 | 01 | 8 | base |
| 2 | 10 | 34 | high |
| 3 | 11 | 42 | base |

The high bit represents a delay of one entire clock period.
The low bit selects the pulse phase. The word following a high pulse
is checked over 49 cells and a base pulse over 38 cells. A later
instruction can change either bit while keeping the other intact.

## One slot

Three 1,194-cell sections act in succession. The middle section
selects the operation. Each receives exactly the western continuation
needed for the next section, independent of the incoming register.

| Section | Ticks | Physical shift | Incoming lane | Outgoing lane |
|---|---:|---:|---|---|
| First | 879 | −315 | A | B |
| Selected middle | 885 | −309 | B | C |
| Third | 883 | −311 | C | A |

The middle choice results in these **whole-slot** transitions.

| Code | Input 0 | Input 1 | Input 2 | Input 3 |
|---|---:|---:|---:|---:|
| `+` | 1 | 2 | 3 | 0 |
| `r` | 0 | 2 | 3 | 1 |
| `m` | 0 | 2 | 2 | 1 |

The first two are permutations. The last can merge two cases and
allows information to be discarded. Exhaustively composing eight
choices gives all 256 functions from four states to four states.
The compiler table is checked in Lean against every case.

| Operation | Outputs for 0,1,2,3 | Eight slots |
|---|---|---|
| Swap the two bits | `0213` | `++++++r+` |
| Toggle low bit if high bit is 1 | `0132` | `+++++r++` |
| Clear low bit | `0022` | `+m++rrmm` |
| Write XOR to low bit and clear high bit | `0110` | `++m+m+++` |

## Physical output and limits

A separate probe tests for state 1. If the final slot ends at tick
`t`, one ordinary cell gives that Boolean at `t+1393`. Its complement
reaches the detector input at `t+6106`. For eight slots starting at
tick zero, the same 193-cell pattern at sites −194 through −2 appears
**only** at tick 2,079,408 in the accepting cases. It never appears
at any time in the rejecting cases. The proof of this all-time
criterion uses the [fixed detector](ALARM.md).

The initial row is a finite patch with a period-two western tail
and zeros to the east. Compiling a longer program changes the patch.
The machine consumes new sections on every slot. Its two live bits
give finite-state control. Reusable unbounded memory and an autonomous
instruction loop remain open.

## Reproduce

Run at the repository root with the native inverse and orbit binaries built.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_wheel 3 2
python -m research.general.grid_revisit.grid_revisit_phase_wheel 2 --table 0110 --short
python -m unittest tests.python.general.test_grid_revisit_phase_wheel
```

The first command checks the trace `3 → 0 → 1` and the fixed marker
near tick 875,566. The second checks an eight-slot XOR computation.
Remove `--short` to include the detector. Replay samples only the
expected report tick and its neighbors. The Lean theorem covers every tick.

* [Transition checker](../../../Rule30/GridRevisitPhaseWheel.lean)
  and [24 certificates](../../../Rule30/GridRevisitPhaseWheelCheck.lean)
* [Physical handoff](../../../Rule30/GridRevisitPhaseWheelRoute.lean)
  and [increment recurrence](../../../Rule30/GridRevisitPhaseWheelCycle.lean)
* [Detector](../../../Rule30/GridRevisitPhaseWheelAlarm.lean)
  and [four launches](../../../Rule30/GridRevisitPhaseWheelInput.lean)
* [Compiler](../../../Rule30/GridRevisitPhaseWheelCompiler.lean)
  and [program execution](../../../Rule30/GridRevisitPhaseWheelProgram.lean),
  especially `transform`, `through`, `all_maps` and `fixed`
