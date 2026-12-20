# A computed control meets a new operand

The [two-input gate](VISIT_QUAD_MEET_ECHO_FORK.md) can send its result into another gate. The second gate consumes a fresh bit D and chooses an arithmetic command. The retained number has no fixed upper bound.

```text
U,V ──► H = U OR NOT V ────────────┬──► clear the count if H
                                    │
                                    └──► G = NOT (H AND D) ──► add A if G
                                                ▲                add W otherwise
                                                D
```

| First gate H | New operand D | Second gate G | New count |
|---|---|---|---|
| 0 | either | 1 | i+A |
| 1 | 0 | 1 | A |
| 1 | 1 | 0 | W |

U and V occupy single sites. D selects one of two 300-cell plates with equal elapsed times. The replay also reads one literal copy of D. An arbitrary list of these commands can run on one unedited row. Each command returns the count in the original representation and leaves exactly the remaining program.

## Replay

The first argument supplies half the initial count. Each following command is `UVD,W,A`. A gate number denotes the first or second gate, and command indices start at zero.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_cascade 2 011,2,3 010,1,1
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_cascade 2 011,2,3 010,1,1 --flip 0 1
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_cascade 2 011,2,3 010,1,1 --flip 0 2
```

The unedited counts are 4 → 7 → 8. In the first diagnostic a single flip sets H high and the unedited downstream gate G becomes low. In the second diagnostic a single flip sets G low directly. Both diagnostics give 4 → 2 → 3. The proof covers setting H high or G low. The simulator samples each selected cell just before its optional flip. Opposite flips have no claimed arithmetic semantics.

## Physical timing

The entry cut is ray 36. For a command beginning at tick T on ray N, each ray r is ordinary site t−r at tick t.

| Offset from T | Ray | Event |
|---:|---:|---|
| 0 | N+6, N+8, N+106 | U, V, D |
| 6 | N+16 | H |
| 216 | N+334 | Remaining pulse count and selected marker |
| 220 | N+332 | G |
| 276 | N+430 | Confirmed count and marker after a second receiver |

For the first command, H is at site −46 and G at site −148. Each operation takes `1572+1392(W+A)` ticks and advances `2344+2080(W+A)` rays. Later headers are prepared through earlier pulse histories. Straight concatenation of initial rows would change the later operands.

## Lean results

* [Equal-sized D plates](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkCascade.lean), [first handoff](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeRun.lean), [second gate](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkCascadePin.lean).
* [Receiver](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeTap.lean), [direct interventions](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeStep.lean), [selected arithmetic](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeOp.lean).
* [Ordinary orbit](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeRow.lean), [arbitrary finite composition](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoForkCascadeProgram.lean).

This is a data-dependent sequence of arithmetic actions. The specification still supplies U, V and D for each command. It does not establish an autonomous universal program.
