# Two zero tests at one site

The [instruction simulation](../../../Rule30/TwoUnary.lean) runs on two
[independent unary inputs](../../double/live/README.md). It accepts either
equality or strict order. Both interpretations use the identical
Rule 30 row, right payload and test site. The selected detector
corresponds to the selected exit of the final instruction.

```
python -m research two_unary 2 5 --strict --word 0x55 --ticks 320
python -m research two_unary 2 5 --ticks 320
lake build Rule30.TwoUnaryGate
```

The first example stops at tick 187 with Y = 2. The second enters
the growX loop at the same tick. On every comparison, a high at
site −121 tells the X instruction that X is zero. Two ticks later
a high at that same site tells the Y instruction that Y is positive.
The reader uses only its current label and this one bit to choose
when and where in the program to continue.

| Current instruction | Site −121 low | Site −121 high |
| --- | --- | --- |
| x | decrement X, go to y after 2 ticks | go to check after 2 ticks |
| y | go to growY after 57 ticks | decrement Y, go to x after 62 ticks |
| check, equality | stop after 57 ticks | decrement Y, go to growX after 57 ticks |
| check, strict order | go to growX after 57 ticks | decrement Y, stop after 57 ticks |

Both grow labels increment the specified counter every 64 ticks
forever. The equality table is the same [six-label program](../compare/README.md)
used in the signed construction. In the unary simulation a growth
value denotes the number of completed 64-tick blocks since rejection.
The observer does not feed any decisions back into the automaton.
The halt detector is the fixed spatial word on sites −64 through 2.
It works with no observer at all.

## A causal check

[TwoLiveTap](../../../Rule30/TwoLiveTap.lean) establishes the two readouts even
on arbitrary occupancy streams, provided the current two beads are
present. At the start of a comparison the X-zero bit occupies both
−121 and −122. Use a separate run for each experiment.

1. Set both X cells to r. This leaves the second test's Y input
   unchanged.
2. Two ticks later set only site −121 to s.
3. At tick 59 the equality detector fires exactly when r is high
   and s is low. The strict detector fires exactly when both are high.
   Neither can fire earlier after the second override.

[TwoUnaryGate](../../../Rule30/TwoUnaryGate.lean) proves this for every possible
future train, every right half-line and all four settings. Reapplying
the two actual readings returns the unmodified trajectory. The
[tests](../../../tests/python/two/test_two_unary.py) repeat the interventions after three
successful loops and independently check the complete instruction trace.

The construction consumes two unary counts. It does not yet grow a
fresh unary operand that is subsequently tested. It proves two specific
decidable programs, leaving a reusable arbitrary program table open.

## Reading a snapshot

[TwoUnaryRead](../../../Rule30/TwoUnaryRead.lean) recovers the instruction and both
register values, including on either infinite increment exit. The last one
moves one site per tick. Its displacement from the initial right payload's
bit length determines the age. Rewind the finite right suffix and locate
the first missing bead of each train.
[TwoUnaryRecognize](../../../Rule30/TwoUnaryRecognize.lean) rejects intermediate
ticks and all ticks after a halt. Increasing the search bound cannot change
a successful answer. Use `two_unary.decode(row, strict=False, width=0)`
for a blank payload, or supply its original bit length. This extra reader
may inspect an unbounded window. Neither the control taps nor the halt
detector needs it.
