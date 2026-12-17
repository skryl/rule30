# An autonomous two-counter branch with a moving alarm

The first instruction computes a zero exit from X. The next local
Rule 30 update combines that exit with Y. An eleven-cell control
region repeats every 64 ticks, with no scanner, writes or adaptive
waits. Both counters are arbitrary natural numbers. On the live
path, this particular loop restores them after four instructions.

All coordinates here are relative to the right-moving frame. Site
`j` at tick `t` is physical site `j+t`. The alarm moves at unit
speed. This result leaves the stationary detector and unrestricted
program simulation open.

## Program and observed rows

| Label | Instruction | Nonzero exit | Zero exit |
|---|---|---|---|
| 0 | DECX | 1 | 2 |
| 1 | DECY | 3 | 4 |
| 2 | DECX | 0 | 0 |
| 3 | INCX | 5 | |
| 4 | HALT | | |
| 5 | INCY | 0 | |

The seed has blank tails. At sites 0 through 10, bit zero first,
put the integer `1711 + 256 [X>0] + 16 [Y>0]`. Sites 8 and 4 are
independently editable raw input bits. The lower region stores
the binary predecessors `max(X−1,0)` and `max(Y−1,0)`. At every
checkpoint the integer value is the stored predecessor plus a
single observed unit bit. These bits are wired as follows. Inactive
labels use the always-blank site 11.

| Tick within lap | Label sites | X unit | Y unit |
|---|---|---|---|
| 0 | 0 at site 0 | 8 | 4 |
| 6 | 1 at 8, 2 at 2 | 6 | 1 |
| 7 | 0 at 8, 3 at 2, 4 at 0 | 5 | 3 |
| 8, live paths only | 2 at 2, 5 at 8 | 8 | 4 |

At tick 6, sites 0, 1, 2 hold exactly `1, [Y>0], [X=0]`.
One tick later the label-4 wire at site 0 holds
`1 XOR ([Y>0] OR [X=0])`. Both controls can be edited independently
at tick 6. The resulting one-step response is NOR on all four
assignments. The [intervention proofs](../../../Rule30/TwoSixValveRotorEdit.lean)
also cover the infinite future of the eight-site alarm.

* On a halting input, flipping only the label-2 wire at tick 6
  eliminates every future alarm.
* With both counters positive, flipping that same site at tick 46
  produces an alarm one tick later and every 64 ticks thereafter.
* With both zero, flipping only the label-1 wire at tick 6 gives
  the first alarm 39 ticks later and then every 64 ticks.

These are counterfactuals. The machine runs without any such edit.

## Register blocks and recurrence

One 17-site guard block precedes the binary fields. The guard is
`97350`. At `−17(i+2)` put `97350 + a + 32b` for predecessor bits
`a,b` at significance `i`. The final block is `10`. At all four
checkpoints, offsets 0 and 5 preserve the payload and offsets 1 and 2
agree precisely before the terminator. A row reader can discover
both integers without an input width. The 17-cell certificate checks
all upper payloads and arbitrary continuations outside the pair.

For `w = 1 + floor(log₂(max(1,X,Y)))` the finite patch has
`17(w+2)+11` cells. The complete suffix returns after

```
64 × 4^ceil(17(w+2)/3) ≤ 64 × (8 max(1,X,Y))^12
```

ticks, by the three-site return theorem. This is a conservative
common period. The controller can cycle many times before the
whole payload returns. A halt, when present, is detected on tick 7.

## All-time observation

The eight-site pattern `10000011` at offset 0 fires exactly when
`X>0`, `Y=0`, and `t mod 64 = 7`. On unedited inputs the seven-site
pattern `0000011` at offset 1 gives the same event. Seven sites are
necessary for exact timing among contiguous patterns starting at
nonnegative offsets. Starting at the halt wire requires eight.
The [lower bounds](../../../Rule30/TwoSixValveRotorShort.lean) use collisions
on four legal inputs. They do not cover arbitrary observer circuits.

## Verification

```
lake build Rule30.TwoSixValveRotorSimulation
python -m unittest discover -s tests -p test_two_six_valve_rotor.py
python -m research two_six_valve_rotor 3 2
python -m research two_six_valve_rotor 3 0
```

[View.advance](../../../Rule30/TwoSixValveRotorSimulation.lean) proves progress
and absence of intermediate alarms. `View.read` and `Shows.unique`
give the current configuration from one row and one of four phases.
`exact` and `seven` need neither phase nor width. Python compares
the physical checkpoints against independent light cones and
source steps. The full, potentially very long recurrence is proved
symbolically in Lean.
