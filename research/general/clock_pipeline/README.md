# A zero test that controls the next arithmetic operation

Each stage takes two lists of signed operands. Let F be the sum of the
fixed list and S the sum of the selected list. The incoming bit is a
physical cell. If it is zero, the stage evaluates F + S. If it is one,
the stage evaluates F − S. The stage writes one if the value is zero.
The next stage reads that cell directly.

The theorem covers every finite list of stages whose visited values are
nonnegative. The two lists at each stage are fresh operands in the
initial layout. **Only the zero flag crosses a stage boundary.** This
construction has no growing store and no program loop.

## Watch a sign change

The first stage has F = S = 1. The second has F = 1 and S = −1. An
incoming zero gives values 2, 0. An incoming one gives 0, 2. Flipping
only the first generated flag interchanges the second results.

| Initial bit | Change the bit at tick 21,744 | Bit at tick 43,488 | First alarm |
|---|---|---|---|
| 0 | No | 1 | Never |
| 0 | Yes | 0 | 1,174,488 |
| 1 | No | 0 | 1,174,488 |
| 1 | Yes | 1 | Never |

The initial bit is at site 535,066. The next two bits are at 528,533
and 522,000. The alarm checks `01010100` at sites −7 through 0 at every
tick. The proof of silence is for **all future times**. The independent
packed replay checks both inputs and both changes through tick 1,174,504.

```sh
python -m research.general.clock_pipeline.clock_pipeline
python -m unittest tests.python.general.test_clock_pipeline
CLOCK_PIPELINE_FULL=1 python -m unittest tests.python.general.test_clock_pipeline
lake build Rule30.ClockPipelineArithmetic Rule30.ClockPipelineEffect
```

The replay needs a C++17 compiler. Each sample is printed as the
little-endian integer for a four-cell strip. Values 8 and 9 have low
bits 0 and 1. The only external write in an intervention trial is the
one indicated change. The two ordinary trials have no external writes.

## Encoding and proof

An operand has a sign and a list of changes in least-significant-bit
order. The first entry gives bit zero. A one in each later entry
toggles the previous bit. For instance `+110` represents +1. Position
i uses 2^i literal tests, so the layout can be exponentially long in
the written operand. A bias determined by operand lengths permits a
comparison using a delay. The encoder installs the tests and the
comparison time without evaluating the branches.

1. [Stage](../../../Rule30/ClockPipelineStage.lean) and
   [Gate](../../../Rule30/ClockPipelineGate.lean) show how two groups
   of tests share a delay. A reset between groups removes the incoming
   bit's effect on F. Each extra unit delays arrival by 34 ticks.
2. [Run](../../../Rule30/ClockPipelineRun.lean) and
   [Result](../../../Rule30/ClockPipelineResult.lean) restore the lower
   row for the next stage. They also place the [fixed alarm](../clock_selector/README.md)
   and prove that the initial rows for a fixed program differ at
   exactly one cell.
3. [Arithmetic](../../../Rule30/ClockPipelineArithmetic.lean) proves
   the signed translation, each intermediate sample and the equivalence
   between an alarm and a final nonzero result.
4. [Change](../../../Rule30/ClockPipelineChange.lean) and
   [Effect](../../../Rule30/ClockPipelineEffect.lean) prove that flipping
   a boundary bit makes the remaining stages run on its complement,
   whenever the new branch also meets the nonnegative-value condition.
