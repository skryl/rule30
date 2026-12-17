# Smaller stationary inputs with programmable instructions

[Sheet](../../../Rule30/TwoColumnSheetPath.lean) retains a chosen set of free
labels while specializing all other instructions in the [stationary
construction](../column_machine/README.md). A single schedule can serve
every legal operation and every pair of destinations at a free label,
including the option of HALT. Both initial operands are free within
the declared range. The eleven-site detector is unchanged.

* Start with the candidate paths for the label count, entry and
  capacity. Discard any whose edges or final HALT contradict a fixed
  instruction. The path generator never follows the supplied machine
  on its actual operands.
* Each remaining trial checks the table entries, X guards, Y guards
  and final destination. Each stage ends with an idle trial. After
  the last nonempty stage the input needs no further jobs.
* [Sheet.detect](../../../Rule30/TwoColumnSheet.lean) proves the stationary
  word appears in an interval exactly when a trial there accepts.
  [Sheet.simulation](../../../Rule30/TwoColumnSheetMachine.lean) advances
  through infinitely many source steps even on a finite list of
  tests. All intervening ticks stay silent on a continuing run.

Any first-halt bound for the particular table and operands suffices.
The [six-label theorem](../column_transfer/README.md) gives a uniform one.
There is also a bound for any number M of labels with at most one
increment per register that leads to a running label. The bound there
is M ((M+1)(2B+25))². It applies to the actual program. Other choices
at free labels must independently meet the hypothesis at larger sizes.

## Exact schedule for 85 programmable instructions

Leave E, label 4 of [the two transfer loops](../column_transfer/README.md),
entirely free. The other five instructions stay fixed. When the
program first reaches E, X is the initial sum plus one and Y is zero.
The following facts hold for all natural operands.

* [A delayed first halt](../../../Rule30/TwoColumnSheetDebit.lean) after more
  than one additional instruction requires E to decrement X and
  jump to HALT on zero. All other choices either stop immediately,
  stop in one step or run forever.
* Starting at E with X = k+1, a delayed reply must return there with
  X = k in at most 4k+3 instructions. Two possible exits just return
  to the original state. Neither can precede a first halt.
* [The largest possible first-halt time](../../../Rule30/TwoColumnSheetSharp.lean)
  at X,Y is exactly 2n²+n+2Y+3 for n = X+Y+1. The example instruction
  attains it. This gives a **sharp shared cutoff of 8B²−4B+3** at
  positive capacity B, including the final stage.

[Gate.generate](../../../Rule30/TwoColumnSheetCode.lean) fills a common layout
with the free instruction and the two operands. [Gate.sent](../../../Rule30/TwoColumnSheetDate.lean)
recovers both operands of the example instruction from one physical
hit date and B. The intervals are common across all 85 choices. The
inverse finds the interval and solves the first-halt date equation.
It never runs the source.

## Cost of a partially fixed table

For M labels let C = 2M²+2M+1. With F free labels, capacity B and
d stages, the input has at most 52(d + C^F B²)+1 sites.
[Sheet.total](../../../Rule30/TwoColumnSheetSpace.lean) assigns each retained
trial to a satisfying completion and operand pair. Distinct first-halt
histories cannot share that witness. [Sheet.width](../../../Rule30/TwoColumnSheetWidth.lean)
accounts for all stage delimiters and the spatial encoding.
The proof counts completions without using them in the layout.

## Replay

```sh
python3 -m research two_column_sheet 1 1
python3 -m research two_column_sheet 2 3
python3 -m unittest tests.python.two.test_two_column_sheet
lake build Rule30.TwoColumnSheetWidth
python3 tests/crosscheck_sheet.py
```

The six-label example leaves E (label 4) free. For B=2 the script
retains 22 trials in 27 stages, 637 ticks and 2,549 input sites.
At X=Y=1 the actual program halts after 26 instructions. The first
stationary hit is tick 612. The test replays the full array for all
85 choices at E and all four binary pairs and compares the detected
stages with 100 steps of direct execution. For B=4 all sixteen pairs
produce distinct hit dates with the example program. At X=2 and Y=3
the only hit is at tick 1,990.

[The Lean prefix compiler](../../../Rule30/TwoColumnSheetFront.lean) filters
impossible prefixes before extending them. It provably preserves the
order of the original jobs. The crosscheck compares all 216,580
time-column bits for B=2 with Python, including trials that reject
and the exact positions of the delimiters.

The Python search uses instruction masks and unary interval bounds.
It prunes a repeated nondecreasing path when its increased registers
took no zero exit. It also tests graph reachability while remembering
only whether each register is positive. A successful decrement from
positive can end either positive or zero, so this approximation keeps
every concrete continuation. The Lean proof uses the full filtered
path list as its specification. The Python optimizations are separate
and are tested by replay. Large free sets can still make the layout
expensive.
