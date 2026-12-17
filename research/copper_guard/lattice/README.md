# What permanent Wicket waiting would require

Every [Wicket](../../coupler/wicket/README.md) that waits forever must develop eastern
rows of unbounded spatial complexity in a specific sense. **For every
positive period and every requested count there is a single snapshot
with that many disjoint failures of the period east of the gate.** This
holds even for a completely unrestricted initial eastern half.

A second result concerns attempts to prove permanent waiting using a finite
graph of local inverse steps. Any successful graph of the kind below would
also give an entire binary family of permanent waits. Its two spatial
blocks would carry arbitrary independent bits at equally spaced sites.
A finite nonblank input would use fixed periodic backgrounds.

Both conclusions are necessary conditions. Existence of a permanently
quiet Wicket remains open. The second conclusion concerns stored binary
inputs and says nothing about reading or modifying those inputs later.

## Why the rows must change

Compare one orbit with a copy shifted east by a fixed positive period.
The gate's eleven-tick column has no matching phase anywhere on the western
Flare background. Consequently the two rows disagree at the gate at least
once every eleven ticks.

A discrepancy immediately west of a clean interval travels east by one
site per tick until information can cross the gap from the other side.
Suppose a time and width bound is already known for finding a given number
of simultaneous discrepancies near the gate. Either the next snapshot
with a gate discrepancy already has more nearby, or it has a discrepancy
followed by a long enough clean interval. That one travels beyond the old
width while new differences reappear near the gate. This induction gives
uniform finite bounds. Taking a sufficiently large count and keeping
spaced discrepancies gives disjoint intervals of any fixed length.

* [Gap](../../../Rule30/CopperGuardLatticeGap.lean) proves propagation across a
  finite interval for arbitrary pairs of Rule 30 rows.
* [Spread](../../../Rule30/CopperGuardLatticeSpread.lean) gives the general
  induction, including the explicit recurrence `horizon`.
* [Wicket](../../../Rule30/CopperGuardLatticeWicket.lean) proves `waiting` for every
  period and count. No graph hypothesis is used.

## Which finite graphs would suffice

Use the [ternary rule](../../coupler/dual/README.md) `G` to label each vertex with
a digit. Give each vertex at least one east successor. Require a time
path printing `11020200111` forever and the following rule for every
existing pair of edges from `u` to `p` east and `s` in time.

```
u ──east──▶ p
│           │
time        time
│           │
▼           ▼
s ──east──▶ q
```

There must be some vertex `q` completing this square with
`G(code(p), code(q)) = code(u)`. The graph admits multiple successors.
The initial eastern binary row is obtained from any east path starting
at the first clock vertex by writing one exactly at digit zero. After
loading this row, every tick is plain Rule 30. Completing a square in
the proof leaves all physical cells unchanged.

1. [Lattice](../../../Rule30/CopperGuardLattice.lean) and
   [Row](../../../Rule30/CopperGuardLatticeRow.lean) prove the local step and
   its physical interpretation. [Period](../../../Rule30/CopperGuardLatticePeriod.lean)
   gives an eventually periodic eastern path whose initial offset and
   period together are bounded by the number of vertices.
2. By the first result, take a snapshot with more disjoint period failures
   than vertices. Use a period divisible by every positive integer up to
   the number of vertices. Two failures begin at the same vertex. The
   segment between them is a closed walk longer than the period.
3. [Loop](../../../Rule30/CopperGuardLatticeLoop.lean) shortens a return to that
   vertex and repeats it to fill exactly one period.
   [Fork](../../../Rule30/CopperGuardLatticeFork.lean) concatenates the long and
   short returns in both orders. The two equal-length walks have opposite
   bits at the period offset.
4. [Weave](../../../Rule30/CopperGuardLatticeWeave.lean) and
   [Phase](../../../Rule30/CopperGuardLatticePhase.lean) admit every concatenation
   at the phase of that snapshot. [Family](../../../Rule30/CopperGuardLatticeFamily.lean)
   proves `binary` with common block size, data position and western
   geometry. The gate is ready and permanently quiet after a common
   warmup of 11 to 21 ticks.

The [Python graph checker](copper_guard_lattice.py) tests the two finite
conditions separately. A graph must pass both. The tests include all
143 western phases and examples separating the two conditions.

```bash
lake build Rule30.CopperGuardLatticeFamily
python3 -m unittest discover tests -p test_copper_guard_lattice.py
```
