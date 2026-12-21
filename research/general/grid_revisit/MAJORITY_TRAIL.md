# A live three-bit comparison controls a growing counter

Start with three bits `h x y`, oldest first, and a counter holding
three clock pulses. Two commands accept a fresh literal input cell
`z` each. A command's `C` or `P` designation is fixed in the layout.

| Command | New register | Counter change | Ticks | Rays |
|---|---|---|---:|---:|
| P, push | `x y z` | 0 | 132 | 198 |
| C, check | `(!y && !g) (!y) z` | `g` | 336 | 500 |

The comparison `g = !h && x && !y` recognizes **010**.
Its value changes the oldest bit of the next register and pays one
extra pulse if true. That pulse remains available to later instructions.
The middle bit retains the previous newest bit in negative polarity.
The projection onto these three bits and the count is irreversible.
Other parts of the underlying row need not forget earlier data.

## The comparison is a physical switch

After the finite program, the same 500-cell field repeats forever.
Each repetition executes C with a zero operand. The next comparison
equals `g && !z`, so zero sustains the decision forever. For example,
start in 010 or 110 with an empty finite program. The two initial rows
differ at site 413 alone. Both evaluate the first comparison at site
439 after 454 ticks.

| Initial word | First three comparison sites | Ticks | Results | Pulse counts before each check |
|---|---|---|---|---|
| 010 | 439, 287, 135 | 454, 802, 1150 | 1, 1, 1 | 3, 4, 5 |
| 110 | 439, 275, 111 | 454, 790, 1126 | 0, 0, 0 | 3, 3, 3 |

A test of causality is possible at **any** such check. Keep the entire
row at that tick and assign only its comparison cell to a bit `b`.
Every later comparison in the repeated tail now returns `b`. The
motion changes with it. An assignment of 1 gives 152 sites west per
348 ticks. An assignment of 0 gives 164 sites west per 336 ticks. The
theorem applies to any program reaching 010 or 110 at the start of the
tail. The natural computation has no interventions.

The contacts move, and the diagnostic follows their moving coordinates.
No fixed halt detector follows from this result alone. The counter
can grow and a generated bit can keep changing it indefinitely. The
three-bit update does not yet test that counter or use an arbitrary
counter digit as an operand.

## Replay on ordinary Rule 30 rows

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_rotor 010
python -m research.general.grid_revisit.grid_revisit_majority_rotor 110 --visits 8 --flip 4
python -m research.general.grid_revisit.grid_revisit_majority_rotor 011 PCPCP 01010
python -m research.general.grid_revisit.grid_revisit_majority_trail 11001011110110
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority*.py'
```

The rotor replay samples pairs in one uninterrupted run. The decoder
receives the command layout and the raw windows, without the operand
bits. It checks the leading train of twelve-tick pulses and identifies
one of the eight marker words. It also samples the individual comparison
cell on C. The command model is used only to verify the completed replay.
The optional `--flip k` makes a separate diagnostic run, sampling the
original contact before toggling it.

## Positions and timing

Let `W` and `T` be the sums of the ray widths and ticks in the table.
At tick zero the row is blank east of `666+W`. Its western exterior
at and west of −16 is a fixed period-500 pattern common to all programs.
The three initialization cells, in order, are `W+413`, `W+215` and
`W+17`. Each command's input is at `17 + width of all later commands`.
No other sites depend on these data bits.

The finite program completes at logical tick `388+T`. At a boundary
with count `i`, the marker follows `i` copies of `200212201220`.
Each digit represents the two cells immediately east of the current
ray cut. Use 2 for a high near cell, 1 for only the far cell high,
and 0 for two lows. At logical tick `t`, with remaining ray width
`R`, the first pair begins at `t+R+1`. The pair advances one site east
each tick. At a C command the comparison appears at ordinary tick
`u=t+12i+30`, site `u+R−15`. The k-th command in the periodic tail
uses `t=388+T+336k` and `R=−500k`. This distinction between logical
placement and actual marker arrival explains the two velocities.

## Proof map

The Lean namespace is `Rule30.Grid.Revisit.Majority.Trail.Rotor`.

* [Shift](../../../Rule30/GridRevisitMajorityTrailRotorShift.lean) and
  [Feedback](../../../Rule30/GridRevisitMajorityTrailRotorFeedback.lean)
  check all 32 register and input combinations with arbitrary incoming
  pulse count and exact continuation.
* [Script](../../../Rule30/GridRevisitMajorityTrailRotorScript.lean) and
  [Stock](../../../Rule30/GridRevisitMajorityTrailRotorStock.lean)
  chain the operations and prove the recurring supply.
* [Pins](../../../Rule30/GridRevisitMajorityTrailRotorPins.lean) and
  [Row](../../../Rule30/GridRevisitMajorityTrailRotorRow.lean) prove
  literal inputs, common exteriors and the unedited orbit.
* [Guard](../../../Rule30/GridRevisitMajorityTrailRotorGuard.lean)
  obtains the actual comparison at offset 15 after 30 local ticks.
  [GateEdit](../../../Rule30/GridRevisitMajorityTrailRotorGateEdit.lean)
  assigns that one bit and proves the new counter and register, even
  with a fresh operand and arbitrary continuation.
  [Physical](../../../Rule30/GridRevisitMajorityTrailRotorPhysical.lean)
  gives the infinite causal consequence on the original row.
* A different [exit](../../../Rule30/GridRevisitMajorityTrailRotorFold.lean)
  exports the pair `(x && (!h || y), y)` in a four-label encoding with
  the count intact.

## Four stored bits

A separate 76-ray, 48-tick [push operation](../../../Rule30/GridRevisitMajorityTrailProgram.lean)
retains the four newest bits while passing through an arbitrary count.
Every pair of distinct register values can be
[distinguished physically](../../../Rule30/GridRevisitMajorityTrailSeparate.lean)
by the same continuation for that pair and incoming count. A
[repeating computation](../../../Rule30/GridRevisitMajorityTrailPulse.lean)
consumes two pushes and a third operand, adds `(x && y) XOR z` to the
count and restores the empty register in 864 ticks and 1,314 rays.
The finite trail replay above checks all four stored bits after each
push. The nonlinear recurring comparison uses the separate three-bit
construction.
