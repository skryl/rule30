# Four stationary cells report two independent controls

The word **1101 at physical sites 5 through 8** reports the outcome
of two tests. On all natural X and Y it occurs precisely on tick 11
when X is positive and Y is zero. This is a second realization of
[the restoring loop](../valve_rotor/README.md). The
[five-site layout](../valve_fixed/README.md) gives its result on tick 7.

## The two controls are physically essential

Read sites 7, 8 and 9 at tick 10. They hold **1, X zero, Y positive**.
One local update at site 8 computes the NOR of the last two cells.
In a counterfactual copy replace just those two cells by bits a and b.
For every initial pair of counters, even when the new controls differ
from the originals, the entire infinite alarm trace is as follows.

| a | b | Site 8 on tick 11 | All detector hit ticks |
|---|---|---|---|
| 0 | 0 | 1 | 11 |
| 0 | 1 | 0 | None |
| 1 | 0 | 0 | None |
| 1 | 1 | 0 | None |

The ordinary orbit has no edits. The four counterfactuals test the
physical dependency of the signal. [Joint.independent](../../../Rule30/TwoSixValveJointSimulation.lean)
proves the table including the absence of every other hit.

The initial positions 11 and 13 hold the two positive flags. The
low end through site 0 alternates, ending on one. Inputs through
site 63 determine every sample needed for the alarm before tick 37.
The alternating wall then pins site 6 high, forcing site 5 low.
This holds for all sixteen combinations of old and new flags.

[Joint.minimum](../../../Rule30/TwoSixValveJointSharp.lean) proves that no
shorter contiguous stationary pattern anywhere can hit at tick 11 on
the (1,0) row while remaining silent on the (0,0) row. These two legal
inputs differ at a single cell. For all 25 placements intersecting
its forward cone, the three-site window on the positive row recurs
on the negative row by tick 25.

## Full states

`Joint.simulation` implements `Two.Realizes` for a six-instruction
program. The first test decrements X when positive. On this branch,
the second test decrements Y when positive, or halts when Y is zero.
The two positive exits are followed by INCX and INCY, restoring the
initial counters. The zero-X path uses another zero test to return.
The machine has a fixed control table and no net growth per lap.

The first 64 cells contain the control and a guard. On the right,
each 19-cell block stores two bits of the binary predecessors. Each
payload is `176912 + a + 64 b`, least significant bit first. The two
data sites 0 and 6 survive at all four checkpoints. The first block
with both sites 9 and 12 low ends the scan. For counters fitting
`w` bits, at least one bit each, the patch has `64+19w` cells.

The full state is sampled in the right-moving frame at ticks 0, 10,
11 and 12 of each complete lap. Registers include one live unit
bit each and the unchanged predecessor fields. The full suffix
from offset −4 returns after `64 × 4^ceil((68+19w)/3)` ticks.
The stationary alarm uses only its four fixed sites and has no
knowledge of this period.

## Verification

```
lake build Rule30.TwoSixValveJointSharp
python -m unittest discover -s tests -p test_two_six_valve_joint.py
python -m research two_six_valve_joint 3 7
```

The replay compares physical snapshots with ordinary two-counter
steps, then checks the alarm in an unedited cone and four edited
cones. The full recurrence and infinite alarm traces are proved in Lean.
