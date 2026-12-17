# Four signals and a stationary Rule 30 detector

An eleven-cell word at sites −10 through 0 recognizes a conjunction of
four signals, once per active trial. The detector is enabled at every
tick. Continuous idle operation, arbitrary signal sequences and a
final idle continuation all use the same pattern and location.

[The machine construction](../column_machine/README.md) connects this detector
to arbitrary two-counter tables and characterizes the cutoff problem.

## Geometry

The word in increasing site order is `11101010101`. On **any** row it
is present exactly when site zero starting at that tick reads nine
ones followed by two zeros. [Column.recognize](../../../Rule30/TwoColumnMarker.lean)
uses the nine-tick shielding result to exclude dependence on the
unspecified right half. Conversely, for a fixed right exterior the
eleven trace values uniquely determine the eleven sites by left
permutivity. No sampling clock or second detector is used.

A trial lasts thirteen ticks. An idle trial supplies all ones to the
column. An active trial supplies

    0 1 A 1 B 1 C 1 D 1 0 0 1

Each of A through D is an independent Boolean signal. The only
adjacent zeros can be at offsets 10 and 11. The nine ticks before
them are all high exactly if A, B, C and D are all true. The hit is
then at offset 1. [Column.allTicks](../../../Rule30/TwoColumnTrial.lean)
excludes stray hits at every offset and across every boundary.

## Preparing the input

[Column.row](../../../Rule30/TwoColumn.lean) uses the repository's
[temporal input compiler](../../../Rule30/Stream.lean). With the right
exterior fixed, the first n prescribed ticks determine the initial
sites 1−n through 0. Appending more values leaves these sites
unchanged. Each input cell can be computed by a finite calculation.
If the trace is high after n ticks, the whole initial row equals the
finite compiler's output with alternating left and blank right tail,
using at most 4n+1 cells.

This is inverse synthesis. The compiler receives the four signals
separately at successive ticks. The initial sites can depend on
several earlier signals. An arbitrary infinite trace need not have
periodic input tails, and a proof that the activity ends does not
by itself give an algorithm for locating its end.

## Check

```sh
lake build Rule30.TwoColumnTrial
python3 -m unittest discover -s tests -p test_two_column.py
```

The Python replay checks all 289 ordered neighbors of the sixteen
signal words and one idle word, in a single orbit. A separate scalar
inverse checks every prescribed trace of length at most seven. Lean
and Python also cross-check every initial cell of two 157-site patches.
