# A fixed zero contact and a live two-state program counter

`Rule30.DoubleRelayWatchClockInput` proves `Two.Realizes` for the program
below, for every independent pair of natural inputs. Its 137-cell detector
at sites −64 through 72 fires **once exactly when Y is even and X is zero**.
In every other case it remains silent forever. The proof covers every
Rule 30 tick, including the infinite spin loop.

| Label | Instruction | Positive exit | Zero exit |
| --- | --- | --- | --- |
| first | DECJZ Y | second | test |
| second | DECJZ Y | first | spin |
| test | DECJZ X | spin | halt |
| spin | DECJZ Y | spin | spin |
| halt | HALT | | |

## Physical execution

Use the namespace `Rule30.Two.Feedback.Five.Watch.Clock`. The encoder
accepts a unary Y prefix of ones, a zero delimiter, then little-endian
binary X. It builds both possible control phases of a guarded binary
bank. Each unary extension applies the same one-tick inverse Rule 30
scan to both phases and exchanges them. It always installs the first
phase. This is an inverse construction. The lower cells can depend
jointly on both inputs.

For a bank of w positive-width binary digits and capacity N ≥ Y + 1, put

- B = ⌈N / 13⌉ and S = B + w + 113
- D = 2048 S and C = 6 (113 + D) + 9 w
- M = S + D

Every pair with X < 2ʷ and Y < N can use this layout. The default
`Clock.encoder` takes w = ⌊log₂(max(1,X))⌋ + 1 and N = Y + 1. The finite
patch occupies [−80 M, C + 1], with `10` repeated outward to the west
and zeros to the east. Its length is linear in Y and the bit length of X.
The large factor in D comes from the general quiet-margin proof.

At each live Y instruction the rightmost one is at C − y, where y is
the current Y value. The cell immediately west of it is the program
counter, zero for first and one for second. Every initial pair therefore
has the same two head bits `01`. One tick decrements a positive y and
reverses the program counter. The cell at C first turns on at tick Y,
when either label encounters zero.

At tick Y + 1 the cell at C is the complement of that final program
counter. It enables the [binary decrement](../guard/README.md) on the
first exit and leaves X unchanged on the second exit. Digit i, starting
at zero, writes its sign at site C − 9i − 7 and tick Y + 12 + 13i.
That very bit passes into the next digit. The raw borrow at site
C − 9w and tick Y + 1 + 13w is exactly the enable bit AND the X-zero
predicate. The receiver sends it into a five-state controller and
then to the stationary detector. Its only possible hit is at

```text
Y + 1 + 13 (w + 113 + D) + 4.
```

`Clock.physical` links all three raw observations and the all-tick
detector. `Clock.install` and `Clock.pair` give the source simulation
and exact detector law on the encoded input.

## Two interventions on the same computation

1. Flip **only C − 1 at tick Y**. By `Clock.switch` and `Clock.edits`
   this gives precisely the full legal row with the opposite PC,
   unchanged X and Y still zero. The next operation switches between
   decrement and hold. For X = 0 this switches the entire future
   between perpetual silence and one hit at the same scheduled tick.
2. Alternatively flip **only C − 7 at tick Y + 12**. This is the
   newly written low-digit sign. All higher opening digits retain
   their original values. The inverted borrow changes the higher
   subtraction. `Watch.Layout.diverted` and `Watch.Layout.effect`
   give the new all-time hit condition, X = 1 or (X = 0 and Y odd).
   This edited row need not be a legal machine configuration.

## Reading the counters

`Clock.StateAt.read` recovers the PC and both counters from the current
row, the layout and any upper bound on the rightmost one. During the
whole Y run `Clock.scanning` uses the fixed bound C + 1. After the
operation the right edge continues to move east. The reader uses its
distance from C to restore the bank phase, even arbitrarily far into
a silent run. `Clock.StateAt.unique` proves that a legal row on a given
layout cannot represent two different configurations.

The X calculation uses only the 22w bank cells and two head cells.
With k = 11w + 1, a return period for this region is
P = 2^(k + ⌊log₂ k⌋ + 1). The current distance determines a phase
correction of less than P. The reader then extracts the digit values
at staggered times over the next 13w simulated ticks. These widths
and phase bounds are independent of the duration of the run.

A second schedule, `Watch.Layout.seed`, uses an odd countdown and
a parity-coded head. It supports arbitrary positive durations per
Y instruction. With duration P the bank itself has its original
phase at every live boundary, by `Watch.Layout.alignedRead`.

## Replaying

```sh
lake build Rule30.DoubleRelayWatchClockInput
python3 -m unittest discover -s tests -p test_double_relay_watch.py -v
python3 -m research double_relay_watch 0 3
python3 -m research double_relay_watch 0 3 --edit-y
python3 -m research double_relay_watch 1 4 --edit-sign
```

Python uses shorter clock padding by default, checks the negative
64-site guard over the early interval and records all 137-site hits
through 23 ticks after the scheduled date. `Layout.clock` takes
`uniform=True` for the much larger Lean padding. The all-time theorem
uses the uniform construction. The finite replay tests use the shorter
padding.

This fixed program consumes Y, controls one X operation and then
halts or spins. It does not alternate repeated X and Y passes or
implement arbitrary two-counter instruction tables.
