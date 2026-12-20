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

## Running forever with two adjacent readouts

There is a second ending for a finite program. Instead of testing
and terminating, the register can refresh both bits forever. A pair
of ordinary true plates takes 1,776 ticks and moves the pulse 612
sites west. It returns the exact incoming state, including its delay.

Every finite program and every starting state in this version share
one period-40,596 western stock and zeros to the east. The input has
two state bits followed by variable-length opcodes. Write `0` for
`+`, `10` for `r`, and `11` for `m`. After the last instruction the
hold loop begins automatically. Each sixth of each 1,194-cell idle
plate contains a synchronizing `010`. This gives a proof that changes
to the initial stock for a program of length *n* stay inside the
interval from −530,335*n* to 121. The bound is conservative.

For a slot beginning at time *t* and location *j* the following are
raw Rule 30 cells. The 35-tick pair works on the hold loop too.

| Time | Sites | Values from west to east |
|---|---|---|
| *t* + 35 | *j* + 33, *j* + 34 | NOT high, NOT low |
| *t* + 117 | *j* − 3, *j* − 2 | NOT low, high |

The two neighboring values at tick 117 have a causal interpretation.
Complement just the first cell in a diagnostic run. If its neighbor is
low, the program receives its original state. If its neighbor is high,
states 2 and 3 trade places before the operation executes. The rest
of the programmed tape is restored exactly. This test can change the
all-time detector on the alarm version. Ordinary execution never
makes these diagnostic changes.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_wheel_hold 3 +r+r --returns 6
python -m research.general.grid_revisit.grid_revisit_phase_wheel_hold 3 +r+r --returns 6 --flip 0
python -m unittest tests.python.general.test_grid_revisit_phase_wheel_hold
```

The finite-patch builder recovers only the part that differs from
the shared idle field. For each inverse of *t* ticks, 2*t* matching
cells beside the unchanged target allow left permutivity to extend
the match forever toward the west.

* [Holding loop](../../../Rule30/GridRevisitPhaseWheelHold.lean),
  [synchronization](../../../Rule30/GridRevisitPhaseWheelSync.lean)
  and [one fixed encoding](../../../Rule30/GridRevisitPhaseWheelFixed.lean)
* [Adjacent observations](../../../Rule30/GridRevisitPhaseWheelRaw.lean),
  [controlled change](../../../Rule30/GridRevisitPhaseWheelEditRead.lean),
  [execution](../../../Rule30/GridRevisitPhaseWheelEditRun.lean)
  and [detector](../../../Rule30/GridRevisitPhaseWheelEditAlarm.lean)

## Repeating the operations themselves

For any *ultimately periodic* instruction stream the
[infinite supply](../../../Rule30/GridRevisitPhaseWheelSupply.lean)
and [period proof](../../../Rule30/GridRevisitPhaseWheelPeriod.lean)
give an initial patch between periodic exteriors. The slot operations
run forever. At each return the register enters the next slot and
the entire remaining western program is restored. In this more
general theorem all four inputs have the same stock for a given
stream. Changing the stream can change the stock. For a prefix of
length *n* and a period of length *p*, put *k* = *n* + *p*. The
western preperiod plus period is bounded by 3582*k* + 2^(5294*k*).
The smaller common stock above is available for every finite
instruction stream followed by the holding loop.

Neither construction provides an unbounded store with runtime writes.
A finite-state controller remains finite-state even when it runs forever.
