# Complete stationary inputs for all two-label counter machines

Every one of the 169 two-label tables, at either entry point and
with arbitrary natural operands, has an effective finite input for
the [same eleven-cell detector](../column_machine/README.md). It watches
sites −10 through 0 continuously. [Twin.start, correct and
single](../../../Rule30/TwoColumnTwinInput.lean) establish the simulation,
halting equivalence and uniqueness of the alarm on the finite row.
The input has alternating left and blank right exteriors.

This covers a decidable class. The [general cutoff
obstruction](../../../Rule30/TwoColumnSeam.lean) still applies for unrestricted
table sizes.

[The three-label extension](../column_route/README.md) allows one
register to control repeated tests of the other.

## The exact cutoff

Let q be the initial label and r the other label. A first halt after
at least two instructions requires q to be the only running label.
An increment returning to q would run forever. A zero exit returning
to q would leave the whole state unchanged. Consequently the only
possible delayed halts take one of two paths.

| Instruction at q | Instruction at r | Initial operand | First halt depth | Unique Rule 30 hit |
| --- | --- | --- | ---: | ---: |
| DEC X, nonzero to q, zero to r | HALT | X = n > 0 | n+1 | 39n+79 |
| DEC Y, nonzero to q, zero to r | HALT | Y = n > 0 | n+1 | 39n+92 |

[Twin.delayed](../../../Rule30/TwoColumnTwin.lean) proves necessity, and
[runX, runY and sharp](../../../Rule30/TwoColumnTwinPaths.lean) give sufficiency
and a worst-case example. If both operands are below B, the first
halt occurs by depth B whenever it exists. For B positive the example
with X = B−1 rules out any smaller cutoff for the shared schedule.
The encoder therefore emits stages 0 through B inclusive.

## Exact width and dates

For B ≥ 2 there is one trial at stage 0, six at stage 1, and two at
each stage 2 through B. There is one additional idle trial per stage.
[Twin.size](../../../Rule30/TwoColumnTwinCount.lean) gives 3B+6 trials of
thirteen ticks each. The finite input contains exactly 156B+313 sites.
These are costs for this layout. The B-dependent bounds are linear
in the numerical capacity, which can be exponential in bit length.

[The order proof](../../../Rule30/TwoColumnTwinOrder.lean) and [the wire
formulas](../../../Rule30/TwoColumnTwinWires.lean) let the generator emit
the later stages in X,Y order using separate equality tests for the
table, the register value and the final HALT. It never steps the
input machine. [Twin.value](../../../Rule30/TwoColumnTwinRead.lean) proves
both date formulas as equivalences **for every positive n**, even
beyond the installed capacity. The date alone distinguishes the
two registers and recovers n.

## Reproduce

```sh
lake build Rule30.TwoColumnTwinRead
python3 -m unittest discover -s tests -p test_two_column_machine.py
python3 -m research two_column_machine 31
```

The last command installs the complete countdown row at B = 32.
It uses 102 trials, 5,305 sites and reports once at tick 1,288.
An optional second argument still requests a finite prefix.
In Python, `complete_pair(program, state)` returns the exact finite
`Row`. The default capacity is a power of two. An explicit larger
capacity changes the trailing material while preserving the hit.

The tests compare the direct late wires against the independent
path sieve, check all 1,352 table, entry and binary operand combinations,
and replay both registers in both label orders. The crosscheck
compares four complete temporal inputs with Lean.
