# Reading both counter amounts from the row

At every comparison instruction of the [split-input
machine](../counter_race/README.md), the label and both
remaining amounts can be read directly from one row. No input
length, launch record or elapsed time is supplied to the decoder.

Call the row z. If z(0) is one, z(1) distinguishes halt from
test X. Otherwise z(11) distinguishes refund from test Y. Scan
both ways from the indicated pivot to the first cells that
differ from the period-143 pattern bit(p + site).

Here A and B are the source registers **at that instruction**.

| Label | p | Pivot | Left mismatch | Right mismatch |
|---|---|---|---|---|
| Test Y | 12 | 0 | −44 − 286 A | 14 + 143 B |
| Test X | 25 | 0 | −18 − 286 A | 144 + 143 B |
| Halt | 25 | 0 | −18 − 286 A | 1 |
| Refund | 12 | 12 | 11 | 130 + 143 B |

On halt B is zero. On refund A is zero. The refund adds one
unit to B so the next sender has its full amount Y − X. The
right mismatch at refund is exactly 143 (Y − X) − 13.

The search can start small and expand until both ends have
been found. At every radius a completed read is exact. If either
endpoint lies beyond that radius the decoder returns no result.
This guarantee applies to the indicated instruction rows. The
proof of when to take the next instruction still uses the
positive delays in the simulation. The subsequent growth phase
uses its three-position observer.

## Example

```sh
lake build Rule30.CompassGrowthCounterRaceEdit
python3 -m research compass_growth_counter_race_read 1 2 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race*.py'
```

| Tick | Label | A | B | Left | Right |
|---|---|---|---|---|---|
| 0 | Test Y | 1 | 2 | −330 | 300 |
| 26 | Test X | 1 | 1 | −304 | 287 |
| 286 | Test Y | 0 | 1 | −44 | 157 |
| 312 | Test X | 0 | 0 | −18 | 144 |
| 341 | Refund | 0 | 0 | 11 | 130 |

## Single-site diagnostics

There are causal paths to the same stationary detector from
both tests. Replacing site 2 on a Y read by v gives 0011 on
the next tick exactly when v is zero. Flipping just site 4
on an X read gives the first hit exactly seven ticks later.
That holds on both zero and positive X tests, including inputs
whose unedited trajectory is silent forever. These separate
interventions are used to check sensitivity.

All results below are in
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race`.

| Results | Guarantees |
|---|---|
| [incomingEdge, exposed](../../../Rule30/CompassGrowthCounterRaceSpan.lean) | A pure interval bounded by two actual discrepancies |
| [frontY, frontX, frontPay, residual](../../../Rule30/CompassGrowthCounterRaceFields.lean) | Physical endpoints and three-site label readout |
| [readY, readX, readHalt, readPay](../../../Rule30/CompassGrowthCounterRaceRead.lean) | Exact partial decoder at every radius |
| [xAlarm, yAlarm](../../../Rule30/CompassGrowthCounterRaceEdit.lean) | Single-site paths to the fixed detector |
