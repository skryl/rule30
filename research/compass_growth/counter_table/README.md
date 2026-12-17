# Arbitrary two-counter tables at moving Rule 30 observations

For every finite [two-counter program](../../../Rule30/TwoMachine.lean) on
`Fin (k+1)`, every starting label and both arbitrary natural register
values, one finite patch with blank tails supplies an infinite sequence
of instruction observations. The row evolves by ordinary Rule 30.
Given the fixed table, **a single post-write snapshot** supplies the PC,
both registers and the new gate bit. A padded bound on the occupied
support suffices. No exact extent, preceding snapshot, register values
or visit number need to be passed to the reader.

The result concerns an **adaptive external observer**. It performs a
table lookup, arithmetic on the registers, a suffix check and a choice
of the next observation time. On ordinary inputs the encoder selects
a slice of the single-marker orbit. Even the occupied width at a visit
encodes the selected state. The alarm equivalence holds at the selected
visits. There is no fixed spatial detector, guarantee between visits or
proof that Rule 30 performs autonomous machine control. In particular
this does not establish `Two.Realizes` or universality.

## One instruction

Use coordinates moving one cell right per tick. At ray i the next
value is the old value XOR the OR of rays i+1 and i+2. For a finite
row with a leftmost one at −w, blank beyond ray zero, write M=X+Y.
The active amount A is Y on a Y instruction and X otherwise. Set

```text
L = max(1 + floor(log₂(max(1,k))), 2M+4)
P = 2^(w+L)
B = 2P
```

At tick P scan for the nearest one strictly below −w. Its distance
D satisfies 2M+4 < D < B. This is a finite calibration of the
[returning pulse](../../../Rule30/WatchHeadClock.lean). For label q define

```text
H = B³ + qB² + MB + D
age = floor((D−1)/2) − A
T = BH + age
```

At local date T the occupied width W is w+2T. It satisfies
2B⁴ ≤ W < 4B⁴. Recover the digits directly from the width.

```text
log₂ B = floor(log₂ W / 4)
H = floor(W / (2B))
D = H mod B
M = floor(H / B) mod B
q = floor(H / B²) mod B
w = log₂ B − 1 − L
```

The active address r=−w−D is blank. Above it the first occupied
ray j=−W+2BH has a pair of ones. The open gap from r to j contains
2A or 2A+1 blanks. The reader divides the gap length by two to
recover A and subtracts from M to recover the other register.

One tick later the measured width is W+2. A decrement reads the
new bit at r. A pair at distance one or two writes a one precisely
when A=0. An increment or halt reads j−1, a previously blank site
which the pair fills. The observer applies the following rule to
the actual new bit.

| Instruction | Bit 0 | Bit 1 |
|---|---|---|
| DECJZ X or Y | Nonzero exit, saturating decrement | Zero exit, balances unchanged |
| INC X or Y | Next label, balances unchanged | Next label, add one |
| HALT | Stutter, alarm suppressed | Stutter, alarm active |

To read from the post-write row alone, subtract two from its measured
width and recover the address above. Invert the one-step update from
right to left. At the output site use the known old blank, ignoring
its new value while recovering the marker. This works even if the
output has been edited. The new bit then selects the column in the
table. In particular the INC gate supplies its unit physically while
the observer does the addition.

## Timing and single-site interventions

The general observer takes each post-write row as a fresh calibration
seed and applies the construction again for the selected target.
Its wait grows exponentially in the previous width. A second observer,
`Fast`, also has a shorter path. For the current post-write width V
and the target's L, it chooses

```text
a = floor(max(0, floor(log₂ V / 4) + 1 − L) / 2)
```

Use the marker row at absolute tick a as the reference, with w=2a.
The target's absolute date a+T is strictly greater than V/2. Compare
the current suffix from the new active address through ray zero with
the marker orbit at absolute tick V/2. When V is even and this finite
check passes, advance the current row by a+T−V/2 ticks. Agreement of
the upper suffix persists under Rule 30. If the check fails, use
general calibration on the current row. Neither path rewrites the row.

Every ordinary visit passes the check. Each new active address is
strictly below the previous address. This follows from preservation
of the rightmost disagreement and strict increase of the power-of-two
marker distances. Thus **flipping just the newly written output at any
ordinary instruction always fails the next check**. The altered row
retains the same measured width and decoded pre-instruction state.
The same observer follows the other column for all future instructions
on the altered row's ordinary orbit. This is a diagnostic intervention,
separate from normal execution.

A changed bit forces a distinct successor for every increment and
every positive decrement. On zero the two decrement exits can coincide
if their labels are equal. HALT always stutters and only its immediate
alarm is suppressed. These degeneracies still change the suffix check.

## Replay

```sh
lake build Rule30.CompassGrowthCounterTableFastReject
python3 -m unittest discover -s tests -p test_compass_growth_counter_table.py
python3 -m research compass_growth_counter_table 1 0 --count 7
```

The example moves X into Y, then Y into X and halts. The starting
PC is 0. Instruction labels are the tuple indices in `EXAMPLE`.
The first absolute date selects the encoded seed. Subtract that date
for ticks relative to the seed, and add one to observe each write.

| PC | X | Y | Bit | Absolute pre-write tick |
|---|---|---|---|---|
| 0 | 1 | 0 | 0 | 268453766 |
| 1 | 0 | 0 | 1 | 68853704715 |
| 0 | 0 | 1 | 1 | 17592190285837 |
| 2 | 0 | 1 | 0 | 4504699206336527 |
| 3 | 0 | 0 | 1 | 1153027057723998226 |
| 2 | 1 | 0 | 1 | 295152408796164128788 |
| 4 | 1 | 0 | 1 | 75558440186941523623958 |

The sparse replay keeps the guaranteed occupied edge and all rays
from r through zero. Unread intervening cells may be arbitrary. It
checks two independent clipped evolutions using opposite packing
directions, one from the offset seed and one from the original marker.
The suffix at and above r returns after B ticks. The exponent and
runtime still grow with the number of visits and register sizes.
Python checks the first altered decision and suffix rejection. All
future steps after intervention are covered by Lean.

For an independent full cone, build `orbit_fast` and run the optional
check. On the one-label DECJZ with both registers zero this verifies
2,097,615 cells including padding at marker tick 1,048,804.

```sh
make orbit_fast
python3 -m research compass_growth_counter_table 1 0 --count 7 --full
```

## Lean entry points

All names are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table`.

| Theorem | Guarantee |
|---|---|
| [prepare](../../../Rule30/CompassGrowthCounterTableInput.lean) | One finite patch for the encoded label and both registers |
| [Holds.written](../../../Rule30/CompassGrowthCounterTableGate.lean) | Correct physical bit at every instruction |
| [Holds.recovered](../../../Rule30/CompassGrowthCounterTableRewind.lean) | Restore the prior marker from either post-write bit |
| [Holds.flip](../../../Rule30/CompassGrowthCounterTableSwitch.lean) | Single-site difference and exact exceptional cases |
| [sparse](../../../Rule30/CompassGrowthCounterTableSparse.lean) | Exact upper suffix and occupied edge after launch |
| [Fast.loop and Fast.equivalent](../../../Rule30/CompassGrowthCounterTableFastLoop.lean) | Positive dates, every state, halt iff a selected alarm |
| [Fast.padded and Fast.switch](../../../Rule30/CompassGrowthCounterTableFastSwitch.lean) | Arbitrary extra padding and all-time alternate continuation |
| [Fast.offset_ray](../../../Rule30/CompassGrowthCounterTableFastRay.lean) | Identity of offset and original marker addresses |
| [Fast.lower and Fast.rejected](../../../Rule30/CompassGrowthCounterTableFastReject.lean) | Deeper addresses and immediate detection of every output flip |
