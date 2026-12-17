# A two-counter comparison writes a register

An unmodified Rule 30 orbit compares two arbitrary nonnegative integers.
The answer controls a Toffoli gate one instruction later. The new bit
then participates in another physical operation during a subsequent
counter instruction.

The Lean proofs are in [DoubleRoute](../../../Rule30/DoubleRoute.lean) and its
imports. All theorem names below are relative to `Rule30.Double.Route`.

## Inputs

Use the ordinary stored double-counter compiler. Set the initial
state to `(A,B,C) = (13,30i,16j)`. Choose two independent bits W and D
using the table below. The mask choice depends only on those two bits.

| W | D | Mask |
|---|---|---:|
| 0 | 0 | 43643 |
| 0 | 1 | 15632 |
| 1 | 0 | 14226 |
| 1 | 1 | 45525 |

The four masks have bit 7 equal to W, bit 9 equal to ¬D and bit 11
equal to ¬W. They share one physical 28-bit port word, 134540628.
The header under that port supplies the data. For all four masks B
vanishes exactly at command 32i and C exactly at command 32j. Each
command takes 64 ticks.

Write Q for `i = j` and measure ticks from the first report,
at `2048 min(i,j)`. Sites are absolute. No external edits, steering
or input-dependent table selection are used in this run.

| Tick | Site(s) | Physical bits in order |
|---:|---|---|
| 1 | 9 | ¬Q |
| 64 | 70, 71, 72 | ¬D, ¬W, ¬Q |
| 65 | 71, 73, 80, 82 | T = D ⊕ (W ∧ Q), Q, W, D |
| 128 | 134 | ¬(W ∨ D) on equality, D otherwise |
| 143 | 160, 161 | ¬D, ¬debit |
| 192 | 198 | T ⊕ (D ∧ debit) = W ∧ (D ⊕ Q) |

The update at site 71 uses the three adjacent inputs directly.
Rule 30 gives `¬D ⊕ (¬W ∨ ¬Q) = D ⊕ (W ∧ Q)`. At tick 128 the
source phase is 11 and B is even. The decrement of C in the
instruction from 128 to 192 is exactly mask bit 11, so
`debit = ¬W`. The later operation clears the written bit if C
decrements and retains it if C holds.

## What makes the write causal

The intervention theorems compare separate runs. They do not supply
any signals to the autonomous computation above.

* Forcing only site 9 at tick 1 to ¬q gives all four outputs at tick
  65 with Q replaced by q. Forcing only site 72 at tick 64 does the
  same. Both results cover all three orderings of the original inputs.
* Forcing site 71 at tick 65 to v and then site 161 at tick 143 to ¬b
  gives `v ⊕ (D ∧ b)` at site 198 on tick 192. The first edit leaves
  both data and debit readings at tick 143 unchanged.
* For fixed b, changing v gives a leading differing cell at site
  `198+t` on every tick `192+t`. For every nonnegative k the actual
  output, including either forced value, appears again at tick
  `192 + k·2^112` and site `198 + k·2^112`. This is a proven common
  period bound for the moving suffix.

The register is downstream of the upper controller. In the frame
moving one site right per tick, the target is on ray 6 and the debit
cell is on ray 18. The upper controller begins on ray 208. The
interventions cannot change any ray above 18, including that
controller. The debit cell carries the actual arithmetic decision and
affects the register. Changing it cannot redirect the source C counter.
A reusable register-controlled counter update remains open.

## A fixed halt detector selected by the data

[DoubleRouteAlarm](../../../Rule30/DoubleRouteAlarm.lean) adds a literal
65-cell word at sites 0 through 64. Its little-endian value is
`0xdaaaaaaaaaaaaaaa`, including a zero at site 64. Write F for the
first report time. The same detector serves all inputs and all
four choices of W and D.

| W | D | Acceptance | Exact firing time |
|---|---|---|---|
| 0 | 0 | Never | — |
| 0 | 1 | i < j | F + 146 |
| 1 | 0 | j < i | F + 133 |
| 1 | 1 | i ≠ j | F + 188 for i < j, F + 169 for j < i |

`Toffoli.Alarm.exactly` and `Toffoli.Alarm.unique` exclude every
other tick, including the infinite future. At equal inputs the
detector stays silent. The two dates are still compiled by the original
signed counter schedule.

The written target directly affects halting. With W = 1 and D = 0,
set just site 71 on the row at F + 65. A zero selects j < i and a one
selects i < j. The corresponding unique matches occur 68 and 72 ticks
after that row. This separate experiment changes no other cell or
part of the program. `Toffoli.Alarm.steer` and
`Toffoli.Alarm.selective` cover both initial levels and all inputs.

The proof checks the finite header on approach to the first report.
During the dark interval between unequal reports, the first 64 cells
settle into a permanent alternating prefix by offset 209, until the
next pulse arrives. This bounds the search independently of the
difference between i and j. Five alternating cells force the preceding
value at the first of them. The long alternating prefix of the detector
therefore requires at least 14 preceding dark ticks once that much time
has elapsed. This excludes the final high pulse and the terminal
ten-tick clock. Even after the separate cell edit, the last high pulse
resets enough cells to restore the clock.

## Proofs and replay

* [DoubleRouteSeed](../../../Rule30/DoubleRouteSeed.lean) proves the dates,
  shared port and exact right half-line at the first report. Earlier
  reports are excluded by the two neighboring counter states. The
  signed schedule also works when a report predates the launch.
* [DoubleRouteToffoli](../../../Rule30/DoubleRouteToffoli.lean) proves
  `Toffoli.compare`, `Toffoli.forced` and `Toffoli.received`.
  [DoubleRouteDebit](../../../Rule30/DoubleRouteDebit.lean) proves
  `Toffoli.debit_eq`, `Toffoli.debit_forced`, `Toffoli.retain` and
  `Toffoli.result`. The finite tables are kernel-checked on concrete
  physical strips for every input ordering and pair of data bits.
* [DoubleRoute](../../../Rule30/DoubleRoute.lean) proves `Toffoli.above`,
  `Toffoli.persists`, `Toffoli.repeat_output` and
  `Toffoli.repeat_forced`.
* [DoubleRouteWrite](../../../Rule30/DoubleRouteWrite.lean) gives a separate XOR
  circuit with phase 2 and masks 25190 and 25191. These differ only
  in bit 0, called w. At tick 8 site 19 carries w. At tick 64 sites
  71–74 carry `(w, w ⊕ ¬Q, i ≤ j, j ≤ i)`. Forcing only the tick 1
  result and tick 8 data produces their XOR at site 72.

```sh
lake build Rule30.DoubleRouteAlarm
python3 -m research double_route 1 1 1 0
python3 -m research double_route 1 2 1 0
python3 -m unittest discover -s tests -p test_double_route.py
```

The replay takes i, j, W and D. The tests compare direct Rule 30
light cones with the moving strip calculation, check all forced
branches and exercise the signed dates on large integers.
