# All two-bit inputs on one physical equality gate

A single stationary clock reports exactly when the two input bits
are equal. Lean verifies all four inputs of the cyclic tag table
`[1, 1, 001, 01, 00]`. The detector checks site 2 for two consecutive
zeros, starting at initialization.

The three inputs that generate a new head all generate **the same
high**. Changing just this cell reverses the verdict in every case.
On `01` and `10` it starts an alarm. On `11` it suppresses one forever.
The receiver therefore responds to both the high and its context.

| Input | Queue after two commands | Generated read at tick, site | First vertical 00 ends | After flipping that read |
|---|---|---|---|---|
| 00 | Empty | No generated read | 9,471,545 | No intervention |
| 01 | 1 | 3,800 at 4,666,731 | Never | 9,471,545 |
| 10 | 1 | 2,776 at 4,665,707 | Never | 9,471,545 |
| 11 | 11 | 27,352 at 4,690,283 | 9,471,545 | Never |

## Logical execution

The first two rules each append one high when they consume a high.
The input `00` drains in two commands. A single generated high at
phase 2 enters a five-command loop. Two generated highs drain after
17 commands counted from initialization. These cases give XNOR.

The [counterfactual proof](../../../Rule30/PentaEqualSource.lean) changes
only the first generated high just before command 2. A singleton now
drains in one step. The pair becomes `01` at phase 2 and enters a loop.
The [physical proof](../../../Rule30/PentaEqualAlarm.lean) establishes this
same reversal for the Rule 30 alarm. It does not assert that every
later queue cell physically implements the altered run.

## What changes at initialization

Only 38 consecutive sites, 4,662,922 through 4,662,959, can differ.
The [canonical encoder](../../../Rule30/PentaEqualMask.lean) uses the ordinary
two steps of `Veil.install`. The phases are 2, 18, 16 and 0 in input
order. Selecting the phase needs only the literal input and two mask
queries. All extra western cells are fixed across the entire domain.

The [date proof](../../../Rule30/PentaEqualDates.lean) follows each active head
and mask lookup through the generated decision. The three genuine
highs arrive at different places and times. The
[installation](../../../Rule30/PentaEqualInstall.lean) preserves each read.
All seven trajectories then pass through one Tidepool station at
4,662,920 on tick 145,708. A high at that appointment makes the
stationary oscillator miss a high at tick 9,471,545. On a low the
clock continues forever. No operator schedules the alarm during a run.

## Verification and limitations

[Seven packed calculations](../../../Rule30/PentaEqualCompute.lean) use
[ordinary kernel checkpoints](../../../Rule30/TideCheckpoint.lean). The
[cursor proof](../../../Rule30/TideCursorLane.lean) covers an edit at any
eligible date and position. Theorems `Equal.alarm`, `Equal.toggle`
and `Equal.causal` have no numerical assumptions.

The receiver date was selected externally by testing all four inputs
and all three edits. There are 223 qualifying slots through tick
200,000. Tick 145,708 is the first. A new date needs a new receiver.
The construction proves a finite equality gate and a causal physical
connection over a range of generated command dates. It leaves open
arbitrary input lengths, repeated reads on one installed receiver and
an intrinsic marker for an unknown halting time.

## Reproduce

```sh
lake build Rule30.PentaEqualAlarm
make orbit_fast
python -m research penta_equal --search 200000 --installed
python -m unittest discover -s tests -p test_penta_equal.py
```

The independent AVX replay checks all source visits, the seven
stationary contacts and the entire disturbed western part of each
receiver at the appointment. The much later site-2 verdicts follow
from the Lean propagation proof.
