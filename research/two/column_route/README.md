# Exact stationary inputs for every three-label table

[Triple.start and Triple.correct](../../../Rule30/TwoColumnRouteInput.lean)
give an effective finite input for every one of the 15,625 three-label
programs with arbitrary natural registers. The same word
`11101010101` at sites −10 through 0 fires once iff the program
halts. The [stationary construction](../column_machine/README.md) tests
candidate paths with a shared schedule. The input generator never
steps the actual machine. This class is decidable.

## Why the last stage is known

Let B be positive with both initial registers less than B. Then
the sharp shared cutoff, including depth zero, is

    max(3B, B+3) stages.

The default capacity is at least two, so it needs exactly 3B stages.
The argument also works on longer tables when the run before its
first halt uses at most two distinct running labels.

1. [Route](../../../Rule30/TwoColumnRoute.lean) names the final running
   instruction q and the other possible running instruction r.
   Three labels always suffice for this description of a first
   halt at positive depth, since at least one label is HALT.
2. If q unconditionally jumps, the first visit to q is the last.
   Otherwise suppose q tests X. When r cannot increment X, a
   continuing q must consume X. A prior zero exit would be repeated
   by the final visit. [The budget proof](../../../Rule30/TwoColumnRouteBudget.lean)
   gives two units per X plus the register tested by r and one unit
   when starting at r. A zero exit of r must leave r or it would
   repeat the same state. [Every continuing instruction spends
   budget](../../../Rule30/TwoColumnRouteDrain.lean).
3. If r increments X, then r must return to q. Following a positive
   q decrement by r would repeat a state. A zero exit through r can
   only be followed by a positive exit to HALT. [The refill
   proof](../../../Rule30/TwoColumnRouteRefill.lean) gives at most X+3 steps
   counting the final instruction. [Exchange of the axes and
   the common bound](../../../Rule30/TwoColumnRouteLimit.lean) cover Y.
4. [Route.sharp](../../../Rule30/TwoColumnRouteSharp.lean) supplies extremal
   tables at every starting label. Increment X once, drain X, then
   take the zero exit to HALT to realize B+2 steps from X = B−1.
   The two-register example below realizes 3B−1.

[Path.cut](../../../Rule30/TwoColumnLimit.lean) makes this a necessary and
sufficient cutoff for exact reproduction of the entire input, even
for a row encoding an immediate halt. The width and timing claims
are specific to this compiler.

## Two operands in one firing date

| Label | Instruction | Nonzero exit | Zero exit |
| --- | --- | --- | --- |
| 0 | DEC X | 0 | 1 |
| 1 | DEC Y | 0 | 2 |
| 2 | HALT | | |

From label 0 the first halt has depth X+2Y+2. For example, (2,0)
and (0,1) both take four steps. They must still produce different
detector dates at the same capacity. [Route.transmitted](../../../Rule30/TwoColumnRouteDate.lean)
recovers the two starting operands from the date and the known
schedule by counting the positive decrements in the successful path.
This is a timing readout using the compiled layout.

Consequently a shared layout needs at least B² active trials for
this one table. [Route.area](../../../Rule30/TwoColumnRouteArea.lean) proves
this by injection, and `Triple.quadratic` bounds the complete
default input size from above. For B ≥ 2 the width lies between

    52(3B+B²)+1 and 52(3B+15625B²)+1 sites.

This is quadratic in the numerical capacity. The input preparation
cost can be higher.

## Replay and checks

```sh
lake build Rule30.TwoColumnRouteDate
python3 -m research two_column_machine 3 --drain 3
python3 -m unittest tests.python.two.test_two_column_route
python3 tests/crosscheck_column.py
```

The example emits 465 trials and 24,181 finite sites. The only hit,
at tick 5,981 in the final stage, decodes to (3,3). The Python API
`complete_triple(program, state)` returns the complete input row.
The optimized generator prunes waits, paths without a possible
terminal label and impossible lower bounds during extension.

The tests expand the allowed instructions for each emitted path and
compare first-halt depths against direct execution for all 187,500
table, entry and binary operand combinations. Separate tests run raw
Rule 30 on examples including all nine operand pairs at B = 3, both
extremal tables and a silent loop. The optional slower crosscheck
compares 1,250 physical sites of two complete two-label rows and
2,171 temporal bits of a three-label input against Lean.
