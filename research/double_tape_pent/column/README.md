# All 3,125 maps share one zero sample

Read the [five-state station](../overview/README.md) at physical site
**−535**. The time convention is the number of ordinary Rule 30 updates
from installation. Any succession of ten-turn maps is allowed.

The bit at **6,566i + 1,253** is high exactly when the output of
pass i is state zero. More strongly, for two runs of the same program
from different initial states **every other reading agrees**, including
all 1,118 ticks of loading and the handoff to the next instruction.
Even distinct nonzero values are invisible to this column.

## A detector with no phase counter

Suppose the tape repeats every k passes starting from the first.
Compare each bit with the bit 6,566k ticks earlier, beginning as soon
as both are available. A mismatch occurs exactly at the sample of a
pass whose zero flag differs from the corresponding flag one period
ago. No comparison dates have to be supplied. The detector uses a fixed
amount of memory for each chosen k.

For example, repeat the map exchanging labels 0 and 1 and leaving all
other labels unchanged. With initial state 1, the flags are 1,0,1,0
and the first differences with the preceding pass are at ticks
7,819, 14,385 and 20,951. With initial state 2, the entire column
repeats from tick zero. A constant sequence of zero outputs would
also be periodic. This test by itself detects a **change**, so a
halting application needs an initially quiet control or a separate
test for early exhaustion.

## An eleven-sample alternative

For a tested collection of maps the word **01010101111** can replace
the period comparison. It ends at 6,566i + 1,260 on every zero output.
Each map must pass two checks. Its first ten bits must agree with the
fixed start of the next pass, and none of its 1,118 early window starts
may give the target. Both checks include the crossings between parts
of a pass. The latter condition is a restriction on this word detector.
The period comparison above uses neither check.

* [PeriodTest.shield](../../../Rule30/DoubleTapePentColumn.lean) tracks the
  command boundary through every 13-tick turn.
* [Answer.late](../../../Rule30/DoubleTapePentColumnTail.lean) accounts for
  the entire return through the next command seam.
* [all_ticks](../../../Rule30/DoubleTapePentColumnRead.lean) proves the exact
  mismatch law from time zero. A finite encoding of any repeating
  command stream is given by [Stream.compile](../../../Rule30/DoubleTapePentPeriod.lean).
* [tested](../../../Rule30/DoubleTapePentColumnPrefix.lean) checks the
  loading certificate against the actual command words.
  [Checked.events](../../../Rule30/DoubleTapePentColumnWindow.lean) reads
  every zero of any stream of such maps.
* [Answer.same](../../../Rule30/DoubleTapePentColumnAgreement.lean) covers
  two different generated packets with the same zero flag.

```sh
lake build Rule30.DoubleTapePentColumnAgreement
python3 -m research double_tape_pent_column
python3 -m unittest tests.python.double_tape_pent.test_double_tape_pent_column
```

The [replay](double_tape_pent_column.py) samples the entire fixed
column on one exact light cone. The infinite statement is a Lean
result. A fixed station still stores only one of five states. A
nonperiodic program can require an infinite western input.
