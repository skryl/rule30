# A physical countdown releases a computed carry

A finite train of 12-tick pulses drives the [four-bit register](VISIT_QUAD.md).
The end of the train carries a Boolean H. The live register and H then
interact on three consecutive ticks. The result returns as a fresh standard
field marker, ready to enter a later command.

An arbitrary western operand of any requested finite length can follow.
Every input here is a finite modification of a blank row on both sides.
No edits or external scheduling are used in the natural execution.

## What is computed

Use command K=0, with data BCDE initially `¬B, C, ¬C, C`. Prepare H on
physical site −9. The western program is independent of H. At a register
event, the two operands B and C are ordinary cells on rays 38 and 39
relative to the field boundary. At initialization those two inputs use
a 42-cell code plus a prepared receiver. One should distinguish their
initial encoding from their later one-cell representation.

| Event | K | Live BCDE |
|---|---|---|
| First read | 0 | ¬B, C, ¬C, C |
| Penultimate read | 1 | ¬B, C, 0, 1 |
| Final read | 2 | B, C, 1, 0 |

The penultimate command physically changes B. The number of operations
before the final read is `m`, paid for by `8192m + 2` pulses. Let
`T = 98304m + 8` be the time of the final read. The following events use
sites `t − n − r` where `t` is time, `n` is the initial pulse boundary
and `r` is the relative ray.

| Tick | Relative ray | Observation |
|---|---|---|
| T | 38 | B |
| T+45 | 37 | ¬H |
| T+46 | 39 | Y = C XOR (B AND H) |
| T+47 | 41 | ¬Y |
| T+163 | 234 | Standard marker carrying Y at the new boundary |

Replacing only B or only C on the row at T selects the corresponding
altered marker without changing the next operand. This is a diagnostic
test of physical control. The theorem for the natural run needs neither
replacement. A smaller AND receiver for C=0 reaches the same marker
format at T+142 on relative ray 190.

## Finite rows and common stock

For a requested continuation of `r` cells, take `k=234+r` for the full
receiver or `190+r` for AND. The common-stock family has
`m = 2 + 3·2^k·j` for any nonnegative j. The initial eastern part uses
a 16-cell header and `5462 + 8192·2^k·j` copies of a fixed 56-cell
record. Then come exactly k western cells followed by zeros. Increasing
j only inserts more copies of the same record. The whole western program,
including its continuation, stays fixed. Varying H changes only site −9.

Why this sparse family? The 12-tick update is unitriangular on every
finite western prefix. Its `2^k`-th power fixes the first k cells. The
given spacing suffices to reuse exactly the same finite receiver and
its operand, with no upper bound on the count. This is a conservative
bound. The more general transfer lemma also covers **every** m with
delay-specific initialization independent of H.

## Direct replay

Build `orbit_fast` and run the smallest member, j=0. It has m=2 and
a full release at tick 196,779. The sample code uses temporal bit vectors
to prepare the 196,616-tick inverse of the western program. It then runs
the ordinary forward Rule 30 light cone and samples actual sites including
the marker and the next operand.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_pulse --operand 101
python -m research.general.grid_revisit.grid_revisit_visit_quad_pulse --operand 101 --flip b
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_quad_pulse.py
```

For BCH=101 the three observed words are 0010, 0001 and 1010. The
consecutive contacts are 010 and the released marker is high. Flipping
just B after its last sample changes the contacts to 001 and the released
marker to low. Both runs deliver the same next operand 01101. The tests
include all eight assignments, both single-cell edit diagnostics and the
four AND cases.

## Lean references and limit

* [Pulse](../../../Rule30/GridRevisitVisitQuadPulse.lean),
  [Gate](../../../Rule30/GridRevisitVisitQuadPulseGate.lean) and
  [Use](../../../Rule30/GridRevisitVisitQuadPulseUse.lean) expose
  every complete operation and both physical contacts.
* [AND release](../../../Rule30/GridRevisitVisitQuadPulseRelease.lean)
  and [full release](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldWriteQuadRelease.lean)
  verify the open-tail receivers.
* [Transfer](../../../Rule30/GridRevisitVisitQuadPulseTransfer.lean),
  [Boot](../../../Rule30/GridRevisitVisitQuadPulseBoot.lean) and
  [Board](../../../Rule30/GridRevisitVisitQuadPulseBoard.lean) install
  finite rows and prove the unbounded family.
* [Edit](../../../Rule30/GridRevisitVisitQuadPulseEdit.lean) and
  [Full](../../../Rule30/GridRevisitVisitQuadPulseFull.lean) prove the
  released value and the two diagnostic redirections.

The old pulse count is spent at this handoff. The returned marker is
physical and has zero residual pulses. It can control a later operation.
This does not yet preserve another unbounded count, regenerate arbitrary
program storage, or give a stationary halting alarm.

## The computed cell can start an unbounded counter

A second full receiver, `--kind switch`, passes the actual Toffoli output
through a common 192-ray block. It emits the marker at T+144. Setting
only the cell at T+46 to either bit forces that value into the new marker.
A following period-152 field supplies an unlimited sequence of gain stages.
At stage j the new count is 0 if the cell was high, or j if it was low.
Each stage takes 96 ticks. A raw zero test nine ticks later at each positive
stage reads exactly the generated bit. The observation site moves after each
report. A stationary detector remains open.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_pulse --kind switch --stations 3
python -m research.general.grid_revisit.grid_revisit_visit_quad_pulse --kind switch --stations 3 --flip y
```

The defaults give marker 1 and three high reports. Inverting only Y at
tick 196,662 gives marker 0 and three low reports. For a finite replay
only the required prefix of the periodic field enters the light cone.
The rest of the row can be blank.

[Switch](../../../Rule30/GridRevisitVisitQuadPulseSwitch.lean)
connects the [one-cell receiver](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldWriteQuadSwitchRelease.lean)
to the finite family above. [Power](../../../Rule30/GridRevisitVisitQuadPulsePower.lean),
[Stock](../../../Rule30/GridRevisitVisitQuadPulseStock.lean) and
[Pump](../../../Rule30/GridRevisitVisitQuadPulsePump.lean) prove the
infinite version with 96i+2 initial commands. Its initial western prefix
can depend on i, B and C. H remains one independent site. The far west
has a common absolute phase for i a multiple of 19 and the east is blank.
One change to Y redirects every future stage. The earlier pulse count is
spent, while a new unbounded count starts on the same orbit.
