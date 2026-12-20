# A two-input conditional assignment on a live count

Two independent cells control a choice between adding to a live count and replacing it. The choice is computed inside a single Rule 30 orbit. The same header and the same two amount fields serve every initial count.

```text
u at −42 ──────────┐
                    ├── u OR NOT v ──┬── high ── clear, then write W
v at −44 ──────────┘   −46, tick 6  └── low  ── keep, then add A
```

Here the initial count is `2h`, with arbitrary nonnegative h. At a more general entry the operation accepts any count i. The amounts W and A are independent nonnegative integers.

| u | v | Gate | Count and marker at tick 168 | Final count |
|---|---|---|---|---|
| 0 | 0 | 1 | 0, M0 | W |
| 0 | 1 | 0 | i, M1 | i+A |
| 1 | 0 | 1 | 0, M0 | W |
| 1 | 1 | 1 | 0, M0 | W |

Even at i=0 the markers differ, so the choice remains available to the next operation. Setting just the gate cell high at tick 6 in the low run selects W and leaves the same unconsumed program suffix. This is a separate causal check. All four normal executions start on the original row and evolve without edits.

## Replay

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_fork 2 0 1 2 3
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_fork 2 0 1 2 3 --force-high
```

The normal output is 4+3=7. The second command assigns the gate high, yielding 2. The script reads raw trits, groups pulses and checks the terminator for diagnostics. It also samples repeated positive tests on the later [Echo](VISIT_QUAD_MEET_ECHO.md) stock. No diagnostic inserts the selected amount or computes the next row for Rule 30.

## Geometry and proofs

A ray r at tick t is ordinary site t−r. The first operation starts on ray 36. Each unit of the count is four Q pulses, each containing twelve trits. The input has the form `Q^(4i) F`. The output again has this form after `1464+1392(W+A)` ticks on a ray `2176+2080(W+A)` places higher. Neither cost depends on the selected branch or input count.

* [Gate](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkGate.lean) and [two outcomes](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkRun.lean) give the raw six-tick control and the marker on the unedited orbit.
* [Operation](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkOp.lean) and [ordinary row](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkRow.lean) connect the marker to two [Trio](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairTrioChoose.lean) gains and a terminating converter. The unchanged suffix can be any tape.
* [Fixed backgrounds](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkStock.lean) give one period-632 western stock and one period-20 eastern stock. Changing u or v affects only its own initial site.
* [First pulses](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkFront.lean) and [full history](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkSource.lean) show what the final port sees from tick zero. Its train has the operation duration divided by twelve, plus four times the selected output count, followed by F. No late start of the observer is needed.

The two operands in this example are supplied at initialization. The generated gate controls later arithmetic. Repeatedly directing future commands with independently evolving memory remains an open construction problem.
