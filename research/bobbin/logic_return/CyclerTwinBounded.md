# A necessary radix for unbounded live tables

Consider [Duo](CyclerTwinDuo.md) on the five-rule source. The period,
radix and five fields at every live key are fixed before the initial
tape is supplied. **If the finite Turing table has arbitrarily long
finite halting runs, its radix must be a power of five.** This
necessity applies to the whole family of passing layouts, even with
different register units and lengths at every instruction.

More precisely, suppose m > 1 divides the radix k and 5 does not
divide m. Choose B with m^B greater than the mass of every west or
east unit in the table. Here mass is the number of labels emitted by
one sweep, with weights 1, 1, 1, 0 and 2 respectively for high labels
0 through 4. Then **every** query about halting by a given move depends
only on the initial state, the head symbol and the nearest B+1 cells
on each side. The radius is independent of the number of moves.

This restriction concerns the frame test. More general encodings and
the five-appendant source itself remain open. The [two-site
example](CyclerTwinWave.md) uses radix 5. A power of five is only
a necessary condition for unbounded halting times.

## Following an excursion

Take any actual path of L left moves and R right moves, ending at a
live instruction. Write n=L+R and H for the total number of sweeps.
Perturb the initial eastern population by k^n times an arbitrary
integer x ≥ 0. The first n digits remain unchanged, so the same
path still works. Each right move divides the perturbation by k.
Each left move multiplies it by k. At the end, the eastern
perturbation is k^(2L) times x. No binary encoding is required for
the added tail. The transition identities hold at arbitrary
nonnegative populations.

Now set x=5^H. By [the phase power bound](../logic_affine/README.md),
a group of 5^H copies of the initial east unit leaves **any** entering
history of H phases unchanged. All k^n groups see the same phases
and emit the same word. The mass increment after H sweeps is thus
divisible by k^n. If E is the east unit in the target layout, its
normalized output gives the exact increment, so

~~~text
k^(L+R) divides k^(2L) · 5^H · mass(E).
~~~

For a net eastward excursion of d=R−L ≥ 0 this implies m^d divides
mass(E). By the time d reaches B, the east unit must have zero mass.
The argument for the western unit reverses the two directions.

## Why a zero-mass field suffices

A word of zero mass consists entirely of label 3. It disappears in
one sweep but can still shift the cursor. Its repeated profile depends
only on the population modulo five.

* If 5 divides k, agreement of the next symbol suffices for the same
  population modulo five.
* Otherwise k^j is invertible modulo five. For a query of j moves,
  add a multiple of k^j to the eastern numeral on one input to match
  the other input's residue. The perturbation argument preserves the
  answer without inspecting anything beyond those j moves.

Compare two tapes initially differing only beyond the first B+1
eastern cells. Until the head reaches displacement B, the next
instruction agrees. At displacement B the eastern unit has zero
mass and the two next symbols still agree. The argument just given
now handles **every remaining time bound**. A second comparison
on the western side gives the stated radius. There are finitely
many neighborhoods of that radius in a finite table. Consequently
one common time bound suffices for all runs which halt. This last
existence argument supplies no effective way of finding the bound.

## Lean

* [Path.replay](../../../Rule30/BobbinLogicReturnCyclerTwinExcursion.lean)
  transports arbitrary distant perturbations along a path.
* [Path.divides](../../../Rule30/BobbinLogicReturnCyclerTwinSlope.lean)
  and [Path.factor](../../../Rule30/BobbinLogicReturnCyclerTwinFactor.lean)
  give the mass divisibility for either side.
* [erased](../../../Rule30/BobbinLogicReturnCyclerTwinLost.lean)
  handles the remaining cursor shift. [localQuery](../../../Rule30/BobbinLogicReturnCyclerTwinWindow.lean)
  combines the eastern and western estimates.
* [bounded and required](../../../Rule30/BobbinLogicReturnCyclerTwinBounded.lean)
  give the uniform time bound and its contrapositive.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinBounded
~~~
