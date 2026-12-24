# Sending a written bit to the next register at light speed

The [nonlinear register series](PrimeSwitchStripCompareOrderBridgeBankTrio.md)
compares two stretches of one orbit. For any two settled ranks whose
ray addresses have the same parity, there is a direct path for the
signal. The bit may wait in its source register. During its flight it
moves right by exactly one physical cell per tick. Both source values
reach both old target values with the same XOR correction.

## A two-flight experiment

Let Q be an independent lower bit. Let R be the comparison result
from the counts (2,1) or (1,2). At tick 2331 the two bits occupy
rays 30 and 118 respectively. Ray j at time t means site j−t.
The dates below are the same in all four executions.

| Tick | Observation |
|---:|---|
| 3934 | Ray 30 contains NOT Q and launches the first signal |
| 3977 | Ray 116 contains Q after 43 rightward steps |
| 3978 | Ray 118 has just been updated and now contains NOT R |
| 327472 | Ray 118 again contains NOT R and launches the next signal |
| 434474 | Ray 214122 contains NOT R after 107002 rightward steps |
| 434475 | Ray 214124 now contains Q IMPLIES R |

| Q | R | First write | Second write |
|---:|---:|---|---|
| 0 | 0 | 1 → 1 | 0 → 1 |
| 0 | 1 | 0 → 0 | 1 → 1 |
| 1 | 0 | 0 → 1 | 1 → 0 |
| 1 | 1 | 1 → 0 | 1 → 1 |

The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_rail.py)
checks each step of both paths directly. The first mask is 1
and the second mask is 0. The second register goes through many
intermediate updates before its value returns. This particular
implication gate, dates and third address are finite observations.
A separate diagnostic run flips the launch bit on ray 118 at
327472. It reverses the later decision and result with the old target
unchanged. No such intervention occurs in the table.

## Why the signal is causal

Let X be the row in ray coordinates at departure and let i be
the source. A rightward step takes the bit on ray i to ray i+2,
XORing it with the OR of the two cells immediately to its east.
Repeating the calculation for d ticks gives the receiving control
on j−2, with j = i+2d+2. The intermediate mask comes entirely
from cells strictly east of i at departure.

[Rail.path, Rail.unchanged and Rail.transfer](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRail.lean)
prove that replacing the source by either bit and changing any
cells to its west leaves the mask, guard and old target unchanged.
The output one tick later is the old target XOR the source XOR the
mask. This is a statement about an alternative initial row at
departure, separate from the ordinary autonomous visits below.

## How far it goes

* [Rail.witness](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailPair.lean)
  finds a write that distinguishes two opposite phases of any
  earlier rank. Otherwise the write decisions and the adjacent
  zero guard would propagate agreement backwards to that rank.
* [Rail.realize](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailContact.lean)
  and [Rail.line](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailTrain.lean)
  use two shifts P and H, the half-periods of the source and target.
  The four possible offsets are 0, P, H and P+H. Each source and
  old-target assignment occurs, with a common flight mask, and
  repeats every 2H ticks.
* [Rail.remember](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailCarry.lean)
  tracks the value after an earlier write through its wait in
  storage. The XOR correction for this wait is common to the four
  assignments, as is the earlier write control.
* [Rail.departure](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailDepart.lean)
  and [Rail.carry](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailLeg.lean)
  join a prior write, the wait, the literal signal and the next
  write. The finite time search observes an existing history.
* [Rail.linked and Rail.counts](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailTower.lean)
  give an infinite sequence on one orbit, with unbounded ranks,
  dates and flight lengths. The destination of one flight is
  the storage used by the next. Some parity occurs at unbounded
  rank. The choice of that infinite subsequence is existential.
* [Rail.first and Rail.all](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailFirst.lean)
  fix the first route on rays 30 and 118. Here the four independent
  input rows use the same departure dates and the same mask.

The general infinite sequence can use different time shifts for
different links. Only the first explicit route has a common schedule
proved across the four input rows. The path proof isolates a bit
at departure. It does not establish that an isolated change at
the much earlier write would produce the same change after the
wait. Higher rays still cannot return data to lower rays.

## Verification

```sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailFirst
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_rail
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_rail
```

The unit tests cover the first flight and compare scalar and native
diagnostics. The last command also checks the long second flights
and the implication table.
