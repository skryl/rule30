# One unit-speed cursor for a stored two-counter program

The [stored-table observer](../counter_stored/README.md)
also admits a version in which the only state retained from tick
to tick is **one cursor position and one direction bit**. There is
no jump at reload. Position changes by at most one on every tick.
The cursor stays between the physical origin and the rightmost
occupied cell. A return to the origin facing back marks the next
instruction observation. The same law works across a one-cell edit.

The position is external to Rule 30. The movement bound applies to
the cursor. Its outbound decision can inspect the entire current
finite crop, compute the distance to the origin, invert many Rule 30
steps, decode a table and do unbounded arithmetic. Those computations
are transient. A machine restricted to what it can read next to its
cursor would be a stronger result. The gated alarm is still an
external observation with no claim of fixed-pattern universality.

## Excursions

At tick zero the cursor is at the origin facing out. At tick one
it faces back at the origin and reads its first instruction. At
any such return let R be the [reload](../../../Rule30/CompassGrowthCounterStoredRead.lean)
computed from that post-write snapshot. The required return interval
is N=1+R. The cursor moves right for ⌊N/2⌋ steps, waits one tick
if N is odd and returns left one step per tick.

The observer discards N. At an outbound position j the elapsed time
since departure is exactly j. Align the current crop by finding its
rightmost one. Reverse j ticks from that aligned crop. The half-line
above ray zero is blank, so each inverse proceeds from right to left.

```text
old(i) = new(i) XOR (old(i+1) OR old(i+2))
```

This recovers the previous observation, including its gate bit.
Recompute N and take one action.

| Condition | Action |
|---|---|
| 2j+2 ≤ N | Move one step right |
| 2j+1 = N | Stay and turn back |
| 2j = N | Turn back and move one step left |

Once inbound, the cursor simply walks to zero. The particular N
on each excursion is visible only in the proof or during transient
recomputation. The implementation's `Mark` contains a site and a
direction. The cursor update gets that mark and the current crop.

At a physical intervention the edit occurs exactly at a return.
Every outbound reconstruction before the edit uses the original
trajectory. Every reconstruction after the edit stops at or after
that changed row. Although the changed continuation can be extremely
slow, the same cursor law retains its unit motion and alarm guarantees.
The position, direction and Rule 30 row receive no reset.

## Verification

```sh
lake build Rule30.CompassGrowthCounterWalkerSwitch
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_walker.py'
python3 -m research compass_growth_counter_walker 1 1 --count 3
```

For the DECJZ X / HALT example the three successive turning positions
are 10206155114059530241, 2380270341112765054977 and
603950490242227785826305. The first and third involve a one-tick
pause. Python checks the boundaries of each excursion, including
the midpoint and return, using the clipped marker period to accelerate
the inverse on the ordinary orbit. Separate tests check every short
binary suffix through width nine, all interval lengths through 100
and 17 consecutive physical updates of both ordinary and edited
outbound runs. The altered replay uses literal inversion. Its first
calibration lower bound is already sufficient to determine these
outbound movements. Lean proves the laws at all later times.

The namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker`.

| Theorem | Guarantee |
|---|---|
| [undo and readback](../../../Rule30/CompassGrowthCounterWalkerRead.lean) | Reconstruct the departure and its exact reload from a later crop |
| [slow and near](../../../Rule30/CompassGrowthCounterWalker.lean) | Move at most one site per tick and stay within distance t at tick t |
| [returns, exact, equivalent and report_at](../../../Rule30/CompassGrowthCounterWalkerLoop.lean) | Correct returns, all-tick alarm equivalence and stored program readout |
| [before_edit and switch](../../../Rule30/CompassGrowthCounterWalkerSwitch.lean) | Same unit-speed cursor using the entire altered Rule 30 trajectory |
