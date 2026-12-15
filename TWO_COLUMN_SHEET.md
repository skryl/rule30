# Smaller stationary inputs with programmable instructions

[Sheet](Rule30/TwoColumnSheetPath.lean) retains a chosen set of free
labels while specializing all other instructions in the [stationary
construction](TWO_COLUMN_MACHINE.md). A single schedule can serve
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
* [Sheet.detect](Rule30/TwoColumnSheet.lean) proves the stationary
  word appears in an interval exactly when a trial there accepts.
  [Sheet.simulation](Rule30/TwoColumnSheetMachine.lean) advances
  through infinitely many source steps even on a finite list of
  tests. All intervening ticks stay silent on a continuing run.

Any first-halt bound for the particular table and operands suffices.
The [six-label theorem](TWO_COLUMN_TRANSFER.md) gives a uniform one.
There is also a bound for any number M of labels with at most one
increment per register that leads to a running label. The bound there
is M ((M+1)(2B+25))². It applies to the actual program. Other choices
at free labels must independently meet the hypothesis at larger sizes.

## Replay

```sh
python3 two_column_sheet.py 1 1
python3 two_column_sheet.py 2 3
python3 -m unittest tests.test_two_column_sheet
```

The six-label example leaves E (label 4) free. For B=2 the script
retains 22 trials in 27 stages, 637 ticks and 2,549 input sites.
At X=Y=1 the actual program halts after 26 instructions. The first
stationary hit is tick 612. The test replays the full array for all
85 choices at E and all four binary pairs and compares the detected
stages with 100 steps of direct execution. For B=4 all sixteen pairs
produce distinct hit dates with the example program.

The Python search uses instruction masks and unary interval bounds.
It prunes a repeated nondecreasing path when its increased registers
took no zero exit. It also tests graph reachability while remembering
only whether each register is positive. A successful decrement from
positive can end either positive or zero, so this approximation keeps
every concrete continuation. The Lean proof uses the full filtered
path list as its specification. The Python optimizations are separate
and are tested by replay. Large free sets can still make the layout
expensive.
