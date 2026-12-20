# A repeatedly used four-bit data path

The [pair construction](VISIT_PAIR.md) extends to four independently
writable bits B, C, D, E on rays 38, 39, 40, 41. Ray `r` at tick `t`
is the physical site `t-r`. Start from the same period-20 eastern tail
and command register. The initial western tail beyond E can be arbitrary.
There are 128 possible assignments of the three command bits and the four
data bits. All of them have a complete transition proof.

The exact marker at rays 13–32 occurs every 98,304 ticks. K advances
modulo eight in five ticks. The table gives the **XOR applied to each old
data bit** by the next marker. All arguments on the right are old bits.
Square brackets denote a truth value.

| K | B XOR | C XOR | D XOR | E XOR |
|---|---|---|---|---|
| 0 | 0 | 0 | ¬C | ¬C |
| 1 | 1 | 0 | 1 | ¬D OR B |
| 2 | 0 | 0 | C | D XOR (B AND C) |
| 3 | 1 | B | [B=C] | [B=D] |
| 4 | 0 | 1 | [B=C] | B XOR C |
| 5 | 0 | 1 | C | if D then B AND ¬C else ¬(B AND C) |
| 6 | 1 | 1 | B XOR C | [(B AND C)=D] |
| 7 | 0 | B | 1 | 0 |

At phase 2 with D initially zero, B and C remain intact and E receives
the Toffoli output `E XOR (B AND C)`. D becomes C.

## An autonomous multiplexer

Start in phase 1. The first transition writes ¬B and ¬D. Phase 2 consumes
both generated values. After two marker intervals the result is

```text
B′ = ¬B
C′ = C
D′ = D XOR ¬C
E′ = E XOR (if B then D else C)
```

With E initially zero the final cell is the selected input. The same
multiplexer recurs once per 32 intervals on an unedited orbit. After
16 intervals K, B, C, D are back and E is inverted. After 32 all seven
return. The rest of the row keeps evolving.

Run the physical simulation with `orbit_fast` built. The second command
repeats the experiment and inverts only the generated D at the middle
marker. `--data` is in order BCDE.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad --data 1010
python -m research.general.grid_revisit.grid_revisit_visit_quad --data 1010 --flip-d 1
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_quad.py
```

| Tick | K | Natural BCDE | Diagnostic BCDE |
|---|---|---|---|
| 0 | 001 | 1010 | 1010 |
| 98,304 | 010 | 0001 | 0001 before the flip at site 98,264 |
| 196,608 | 011 | 0001 | 0010 |

Changing that generated bit inverts the final E for every input.
The intervening cell is needed even when the original selector chose C.

## Proof path

* [Lane](../../../Rule30/GridRevisitVisitQuadLane.lean) and
  [Sweep](../../../Rule30/GridRevisitVisitQuadSweep.lean) verify 64
  trajectories with E low, each split into 128 connected segments of
  768 ticks. Python `certificate()` reconstructs the packed inputs.
* [Clock](../../../Rule30/GridRevisitVisitQuadClock.lean) composes
  all 128 transfers on one orbit with the fixed eastern tail.
* [Run](../../../Rule30/GridRevisitVisitQuadRun.lean) proves the table
  for arbitrary E. Altering only this last bit preserves every lower
  ray and hence complements E at every later time.
* [Controller](../../../Rule30/GridRevisitVisitQuadController.lean) and
  [Mux](../../../Rule30/GridRevisitVisitQuadMux.lean) establish all
  iterations, the multiplexer and its one-site intervention.

This is finite control in a moving frame with a fixed command sequence.
The western tape is an unbounded operand of the larger evolution.
No construction here makes that tape select a later command or produces
an intrinsic halt alarm.
