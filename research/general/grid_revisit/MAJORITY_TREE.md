# Nested population lookup on a finite board

A table can now contain other tables. Each node counts its own m input
bits and selects child 0 through m. The children at one depth share a
shape, but hold independent votes and payloads. The selected leaf
supplies two further bits D and E. One ordinary Rule 30 orbit exposes
D, then D OR E, then the carry from incrementing that result.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_tree 1,1 10001011000 --flip
```

This input splits into root **1**, left branch **0 00 10**, right
branch **1 10 00**. Both choices select the second child, so the
answer comes from the last pair, 00. The 880-command board occupies
216,553 cells with blank exteriors. At tick 84,477 the selected
D is 0 at site 0. The OR and carry are both 0. A separate diagnostic
changes only that one generated bit. Both later results become 1.

A larger replay with shape `1,1,1` and bits `11001000000110010101111`
uses 12,344 commands and 3,036,697 sites. Its first marked leaf is
(1, 1, 0) at tick 1,189,029. Both examples were run with the AVX512
runner.

## One walk without evaluating the addresses in advance

A leaf is the [four-command record](MAJORITY_LOOKUP.md) W, V, A, S.
The first two commands load and combine D and E. The last two
increment and restore that result. The number of full pulses entering
the next record is unchanged.

A subtree occupying S instructions always leaves F additional full
pulses. Its spacing L satisfies 2(F+L) = 13S. At a leaf, S=4, F=0,
L=26. To branch on m votes above identical-size children, use this
fixed order.

1. For each vote, write its bit and run L conditional additions for
   a high bit. This credits L pulses for each one.
2. Install all m+1 children in order.
3. For each vote, write a second bare copy and run L conditional
   additions for a low bit. This credits L pulses for each zero.

The first two steps choose a child. The third ensures that the next
subtree sees exactly mL + (m+1)F new pulses regardless of the votes.
The parent spacing becomes 13m(L+1)+L. No complements, counts or
selected values are supplied as initial inputs.

For a node with j high votes, child i sees a surplus of (j−i)L
relative to its own first sample. Every candidate in a child has an
internal sample age less than L. Earlier siblings therefore stay
passive at every candidate time, and child j receives exactly the
charge its own lookup needs. This argument applies at every depth.
All children run. The selected path is the first one whose scheduled
read becomes active.

## What the reader measures

The shape determines the candidate times. A leaf with d preceding
commands has time t = 201 + 168d + 78(d−d₀), where d₀ is the number
of commands preceding the first leaf. The reader takes the first
sample marked high at t+4. All shapes use these sites.

| Tick | Site | Earlier samples | First marked leaf |
|---|---:|---:|---|
| t | 0 | 1 | D |
| t+4 | 4 | 0 | 1 |
| t+168 | −78 | 1 | D OR E |
| t+172 | −74 | 0 | 1 |
| t+336 | −156 | 1 | 1 |
| t+340 | −152 | 0 | NOT (D OR E) |

For R explicitly installed leaves there are 3R−1 input bits.
Every vote occupies two raw cells. Each leaf operand occupies one.
All other cells are fixed by the shape. The program has fewer than
27R⁴ commands. S commands need 73+246S cells and every measurement
finishes by tick 246S.

This is a scheduled readout. Between-sample and later behavior is
unrestricted. The tree construction repeats a shared subtree for
every path that uses it. Converting a layered graph with many paths
to this tree can cost exponential size. A common outgoing port for
the selected result, reusable branch targets and an intrinsic halt
criterion remain open.

## Lean statements

The namespace is
`Rule30.Grid.Revisit.Majority.Signed.Lookup.Station.Tree`.

- [Plan](../../../Rule30/GridRevisitMajorityTreePlan.lean) proves
  charge compensation and geometry.
- [Path](../../../Rule30/GridRevisitMajorityTreePath.lean) proves
  strict early surplus and equality at the requested leaf.
- [Control.lookup](../../../Rule30/GridRevisitMajorityTreeControl.lean)
  proves the orbit, first marked sample and single-bit intervention.
- [Bounds](../../../Rule30/GridRevisitMajorityTreeBounds.lean) proves
  the polynomial size and timing estimates.
- [Copies](../../../Rule30/GridRevisitMajorityTreeCopies.lean) and
  [Pins](../../../Rule30/GridRevisitMajorityTreePins.lean) verify
  input coverage and the constant exterior.
