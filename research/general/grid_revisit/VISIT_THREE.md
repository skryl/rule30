# A reusable three-bit incrementer in 38 cells

Three individual Rule 30 cells hold the register. At a local instruction
word, Rule 30 increments the register modulo eight in five ticks. The
result returns as the next input on the same three moving rays. A single
initial row runs forever. All eight inputs use the same blank west and
period-20 east.

## Literal board

Use ordinary physical site order from left to right. Place these 38 bits
at sites −37 through 0, with b2 the most significant bit.

```text
    register       instruction             fixed cells
    b2 0 b1 0 b0   11010110001110010010    0111000100001
```

Every site strictly west of the patch is zero. Starting at site 1 repeat
`01101001010011010011` forever to the east. Only −37, −35 and −33 change
when loading a different register value. No bits specify future readout
times or answers.

Let ray r mean site t − r at tick t. A launch occurs when rays 32 down
through 13 form the displayed 20-cell instruction. This happens at
exactly the multiples of 98,304, beginning immediately at tick 0. At a
launch and five ticks later, read rays 37, 35 and 33 in that order. The
two intervening rays are zero both times.

The instruction and the five register cells alone force the increment
for arbitrary exteriors. The rest of the board makes the instruction
return indefinitely. The 98,299 ticks from one output to the next input
are part of the same unedited orbit.

## Watch a carry and test a write

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_visit_three
python -m research.general.grid_revisit.grid_revisit_visit_three --write 0 1
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_three.py
```

The runner searches every tick for the raw instruction, excluding the
register cells from the match. The table uses the default initial value 5.

| Trigger tick | Ordinary orbit | Separate intervention trial |
|---|---|---|
| 0 | 101 → 110 | 101 → 110 |
| 98,304 | 110 → 111 | 001 → 010 |
| 196,608 | 111 → 000 | 010 → 011 |

The trial replaces 110 with 001 after sampling the first output at tick 5.
At that tick the affected sites are −32, −30 and −28. A one-bit change
can be tested with `--write 0 7`. The intervention is a diagnostic.
During ordinary execution, every increment and every later read occur
inside Rule 30.

## Why this is feedback

Take any output on any iteration and assign its three cells any new
three-bit value v. Keep all other cells unchanged. The next input is v,
and the rest of the infinite execution increments from v. The launch
signal retains exactly the same timing. This rules out a stored second
copy silently supplying the next register value. It also shows that the
low bit of one result can affect both higher bits on the next operation.

The register has eight values and the recurring operation is fixed.
The marker follows a moving boundary. These results leave open larger
writable registers, data-dependent instruction selection and a stationary
halt alarm for a universal computation.

## Proof map

- [ThreeController](../../../Rule30/GridRevisitVisitThreeController.lean)
  gives `controller` for all ticks and `writable` for a write at any output.
  [ThreeCompact](../../../Rule30/GridRevisitVisitThreeCompact.lean) and
  [ThreeWind](../../../Rule30/GridRevisitVisitThreeWind.lean) prove the
  38-cell loader and the periodic drive.
- [ThreeLocal](../../../Rule30/GridRevisitVisitThreeLocal.lean) proves
  the 25-cell local implication with arbitrary exterior, including after
  assigning fresh inputs.
- [ThreeSignal](../../../Rule30/GridRevisitVisitThreeSignal.lean) and
  [ThreeSignalCheck](../../../Rule30/GridRevisitVisitThreeSignalCheck.lean)
  exclude every other trigger time by packed comparison over a period.
- [ThreeLane](../../../Rule30/GridRevisitVisitThreeLane.lean),
  [ThreePeriod](../../../Rule30/GridRevisitVisitThreePeriod.lean) and
  [ThreeGate](../../../Rule30/GridRevisitVisitThreeGate.lean) check two
  pages of 512 independent 38-bit lanes, each advanced by 64 pulses.
  The resulting 65,536 pulses account for eight full register operations.
  The test regenerates the packed lane data.
- [ThreeStock](../../../Rule30/GridRevisitVisitThreeStock.lean),
  [ThreeWrite](../../../Rule30/GridRevisitVisitThreeWrite.lean) and
  [ThreeLoop](../../../Rule30/GridRevisitVisitThreeLoop.lean) derive the
  initial construction from the [repeating arithmetic orbit](VISIT_CYCLE.md).
  Its aligned clock is then replaced by the compact period-20 drive.
