# Reloading a countdown from a generated branch

A live countdown can now decide the length of the next countdown on the same ordinary Rule 30 orbit. This includes reloading a positive count from zero. The next operation sees the entire replacement pulse train and the same untouched continuation for either branch. No edits are used in the ordinary construction.

There are two guarantees.

* An infinite legal instruction sequence runs forever. For an ultimately periodic sequence, Lean proves that all initial countdown values can share one ultimately periodic west program and the same period-20 eastern phase. The first countdown cut is always ray 36.
* Any finite number of complete operations can also run beside a second independently loaded counter that keeps rising forever. The finite program must fit in the protected region of that second count. The two guarantees have separate initializers.

The computational limitation is important. An instruction selects between two supplied natural numbers. With an ultimately periodic instruction stream the set of possible replacement counts is finite for that stream. The second count currently grows independently. This is still short of a machine that can alter an unbounded counter repeatedly under its own program control.

## Instruction semantics

Each record contains four fields `k,b,lo,hi`. The current countdown h must be at least k. After waiting k turns, the operating rule is

```
z = (k < h) AND b
next_h = hi if z else lo
```

Here k, lo and hi are arbitrary nonnegative integers and b is a bit. A turn is 96 ticks, corresponding to eight Q pulses, each twelve ticks. The test at k is valid even when it consumes all h turns. The exhausted case is identified by a particular 26-trit word F described in the [two-count demonstration](VISIT_QUAD_MEET.md). No behavior is asserted for an instruction that waits past the end of its countdown.

The statement is compositional. A replacement count has exactly the same representation as the incoming one. Later records can choose different wait lengths, toggle values and reload sizes.

## Four operations in a single run

From the repository root run

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_loop 0 0,1,3,0 0,1,1,0 0,1,2,0 0,1,1,0
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_loop 0 0,1,3,0 0,1,1,0 0,1,2,0 0,1,1,0 --flip-at 0
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_quad_meet_loop.py
```

The second command changes only the first generated AND cell after reading it. That one change affects all four later countdowns.

| Observation | Ordinary | First gate flipped |
| --- | --- | --- |
| Counts, including input and final output | 0, 3, 0, 2, 0 | 0, 0, 1, 0, 1 |
| Gate bits before any edit on that step | 0101 | 0010 |
| Standard marker polarities | 1010 | 0101 |
| Separate rising count at turns 0, 1 and 76 | 88, 89, 164 | 88, 89, 164 |

The runner compiles the same program region independently of both initial counts. It samples the entire Q history through F for every count, every live gate and marker, and the three full outer trains. The diagnostic is a separate orbit. The ordinary independent-counter theorem covers every later visit.

## How the selected count is written

The [AND receiver](VISIT_QUAD_MEET_NAND.md) supplies M0 when z is true and M1 otherwise. Each gain word takes 152 rays and 96 ticks and adds one pulse exactly on M0. Marker inversion and the final common terminator are both verified from literal records.

| Stage | Width in rays | Ticks | Effect |
| --- | --- | --- | --- |
| Wait and issue | 223 | 96k + 140 | Generate z and emit M(!z) |
| First bank | 1216 hi | 768 hi | Add 8 hi pulses on z = 1 |
| `010000` | 90 | 60 | Complement the marker and keep the existing count |
| Second bank | 1216 lo | 768 lo | Add 8 lo pulses on z = 0 |
| `110110100110110100000` | 354 | 240 | Replace either marker by F and retain all pulses |

The final record sequence emits exactly twenty extra Q pulses in both branches. Advancing 240 ticks consumes these twenty and restores the entire program suffix. Thus the total duration is `440 + 96k + 768(lo + hi)`, and the cut advances by `667 + 1216(lo + hi)` rays. Both formulas are independent of the live choice. At a stage beginning at time T and ray r, the gate is the raw bit at time `T + 96k + 40`, ray `r + 30`. Ray v at time t is the ordinary site t−v.

The two-bank update also accepts a separate incoming register of 8i pulses and adds the selected amount to i. Feeding that stronger interface directly from a prior count-preserving test remains an open task.

## Infinite trajectories and fixed backgrounds

For an arbitrary instruction list the code for any finite prefix of the initial row depends on finitely many instructions. The infinite constructor takes this consistent limit and never patches the row during evolution.

If the instruction tail repeats, then exactly the same full program suffix returns at two different dates and cuts. The existing `Renew.periodic` theorem uses left permutivity to infer an eventual spatial period of the initial row. This is an existence proof with a finite bound. The period can be much larger than the program. The short replay above uses the finite-prefix initializer with a second counter.

Another choice of program is to connect a single generated gate directly to endless gain material. In that case the generated AND determines whether a new count grows forever or stays at zero. A single-site replacement changes the entire infinite choice. The common west for this version is the 152-ray gain field at phase 8.

## Lean map

These modules have prefix `GridRevisitVisitQuadPulseBeatMeet`.

| Suffix | Result |
| --- | --- |
| Growth, Infinite, Stock | Conditional unbounded growth, raw reports and common periodic exteriors |
| Reset, Convert | Balanced reconstruction of F and preservation of the entire incoming pulse count |
| Invert, Mux | Count-preserving marker inversion and two arbitrary reload banks |
| Loop | A single composable instruction with a diagnostic replacement |
| LoopStock, LoopInput | Infinite compiler, common cut and aligned eastern phase |
| LoopRun, LoopPeriodic | Every instruction on one orbit and common ultimately periodic exteriors |
| LoopKeep | Finite instruction projection with an independent and indefinitely rising count |
