# Two independent amounts race to a fixed stationary detector

One half of the initial row encodes X and the other encodes Y. Watch
for **0011 at sites −2 through 1 at every tick**, starting from zero.

* If Y ≤ X, the first hit occurs at tick 286 Y + 26.
* If X < Y, the detector stays silent forever. The same trajectory
  supports the [joint growth loop](../counter_joint/README.md)
  with the positive remainder Y − X. Each round triples that amount.

No comparison, choice of future labels, or stop time is required in
the encoder. The finite patch has a fixed period-143 left exterior
and a blank right exterior. Every run is ordinary Rule 30.

## One instruction at a time

The twenty labels comprise the following four and the sixteen growth
labels. Each positive DECJZ decrements its register before branching.

| Label | Instruction | Positive exit | Zero exit |
|---|---|---|---|
| 0 | DECJZ Y | 1 | 3 |
| 1 | DECJZ X | 0 | 2 |
| 2 | INC Y | Enter the three-unit Y to X transfer | |
| 3 | HALT | | |

At the start of pair i the program has X − i and Y − i left.
The Y test advances 26 ticks. The X test advances 260 ticks on
success or 29 on zero. The refund takes nine ticks. It replaces
the last unit taken from Y before X ran out. This leaves exactly
Y − X in the sender and zero in the receiver.

The branch choices are literal nearby reads and writes. All times
in this table are relative to 286 i.

| Read tick | Input sites | On zero | On positive | Next tick |
|---|---|---|---|---|
| 25 | 0, 1, 2 | 100 | 101 | Site 1 is 1 on zero |
| 52 | 2, 3, 4 | 000 | 001 | Site 3 is 1 on positive |

The second read occurs only after a positive Y test. For each row,
changing the last input bit alone changes the actual written bit.
At a Y zero that very write completes the stationary detector.
The phase table is used to follow individual instructions. The
detector needs no clock, input lengths, or moving probes.

## Geometry

Write W(j) for the period-143 bit at index 12 + j of the
[Flare pattern](../../../Rule30/CompassQueueFlareBase.lean). One tick
changes the phase by 39. The two initial fields meet at site 0.

**Nonnegative sites depend only on Y.** Copy W up to but excluding
site 13 + 143 Y. Append 111 and leave the rest blank. This is
already a certified leftward wave. Its first 0011 at the detector
would occur after B = 286 Y + 26 ticks.

**Negative sites depend only on X.** Set T = 286 X + 55. On W
change only site 11 from zero to one and pull this target back
through T ticks, retaining the periodic material above the moving
boundary. A Rule 30 output and its two higher inputs determine
the remaining input by XOR with their OR. This determines the
entire lower field. The implementation performs eight such
operations at a time. Only the negative sites of this launch
are used. Its rightmost change is at 11 − T. The left pattern
is already exact before 6 − 143 (64 X + 13).

The rightmost change travels one site right per tick. When Y ≤ X,
the stationary window remains ahead of this front through tick B.
When X < Y, the incoming wave stays far enough away that the lower
field installs the high shield at T. Only fourteen ticks before
this installation need a local check. A kernel-checked strip
covers them. After T the high shield protects the receiver even
against an arbitrary upper continuation. At T + 9 the recurring
transfer reads its first growth instruction.

## Replay

```sh
lake build Rule30.CompassGrowthCounterRaceCode
python3 -m research compass_growth_counter_race 2 2 --backend python
python3 -m research compass_growth_counter_race 1 2 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race.py'
```

For X = Y = 2, the third Y test reads 100 at tick 597 and the
first 0011 occurs at 598. For X = 1 and Y = 2, the second X test
reads 000 at tick 338. The high socket appears at 341. The first
growth leg starts at 350 with one unit in Y and finishes with
three in X. The default replay checks every detector tick through
4361 in this example. Use `--legs 0` for just the comparison and
handoff, or a larger number for more transfers.

The Python tests include separate one-cell interventions, exact
readout on mixed zero and positive inputs, and a trajectory with
three growth legs. The Lean results cover arbitrarily large inputs
and all future times on the silent branch.

## Verification and limits

Names are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race`.

| Results | Guarantees |
|---|---|
| [under, leftFront, incoming, arrival](../../../Rule30/CompassGrowthCounterRace.lean) | Independent fronts and their positions |
| [armed, trace, dark](../../../Rule30/CompassGrowthCounterRaceShield.lean) | High socket and the transition strip |
| [wins, quiet, verdict](../../../Rule30/CompassGrowthCounterRaceResult.lean) | Exact first hit and infinite silence |
| [xRead, xGate, yRead, yGate](../../../Rule30/CompassGrowthCounterRacePins.lean) | Raw inputs, writes and single-site alternatives |
| [program, entry](../../../Rule30/CompassGrowthCounterRaceMachine.lean), [chooseX, chooseY, simulation](../../../Rule30/CompassGrowthCounterRaceSim.lean) | One ordinary two-counter instruction per simulated step |
| [separate, launch, realizes, behavior](../../../Rule30/CompassGrowthCounterRaceCode.lean) | Binary encoding, fixed-coordinate split and detector theorem |

This is a fixed comparison program. The growth phase uses the
three-position observer of the joint construction. Its alternating
rates are fixed and the high shield makes later halting impossible.
Making further arbitrary counter instructions change a subsequent
halt decision remains open.
