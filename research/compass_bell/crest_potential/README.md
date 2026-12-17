# Phase potentials for unequal cyclic tag writes

[Potential.Law.construction](../../../Rule30/CompassBellCrestPotential.lean)
gives a fixed detector and a passive frame reader for every binary
input of a table satisfying a finite difference equation. It includes
the [aligned tables](../crest_aligned/README.md) and all
[two-residue tables](../crest_uniform/README.md). The latter's
upper bound on first reporting depth drops from p⁴ to p². Other
tables can have both unequal length residues and unequal population
residues.

## Finite equation

Use phases modulo p. Assign a weight L(q) equal to the length
of the appendant at each unmarked phase q, modulo p. The marked
weight can be chosen freely. Seek a function F on the phases
satisfying, for every unmarked q and starting phase r,

    F(r + L(q)) − F(r) = sum of L(r + i) over the ones i in rule q.

The Python solver tries every marked weight. Each directed edge
from r to r + L(q) specifies a difference between two values of
F. In each component pick a zero and propagate differences along
edges in either direction, rejecting any inconsistency.
[PotentialBase](../../../Rule30/CompassBellCrestPotentialBase.lean)
specifies the full finite condition. The Lean proof checks
supplied laws directly.

Length residues all zero give L = F = 0. Common length and
population residues L and C give F(r) = C r, by
[PotentialIncludes](../../../Rule30/CompassBellCrestPotentialIncludes.lean).

## Why a pair suffices

For each one write down its own phase q and the phase b where
its appendant will begin. Let r be the phase immediately after
the current generation, let s be r plus the sum of the current
weights, and set e = s − F(r). The first b equals r. For later
ones, b is r plus the sum of the weights of earlier ones.

For any prefix before the first mark, the equation telescopes.
The corresponding prefix of the generated tape has accumulated
weight F(b) − F(r). Its own writes therefore start at e + F(b).
At the end of the pass the same identity proves that e is
unchanged. [PotentialMap](../../../Rule30/CompassBellCrestPotentialMap.lean)
proves these equalities for actual cyclic tag frames.

For each e build a graph on p² pairs. The children of (q,b) are

    (b + i, e + F(b) + sum of L(b + j) over earlier ones j)

for the ones i of appendant q. Starting with all marked pairs,
repeatedly include their predecessors until this set stops
growing. The maximum number H of distinct layers among the
p graphs is at most p².
[PotentialPass](../../../Rule30/CompassBellCrestPotentialPass.lean)
proves that any first report occurs in generation d < H.
This is a decidable family. An unrestricted local alarm remains
open.

## Installation and passive readout

The initial length residue and one prefix scan give all input
pairs and the invariant e. For each layer of the corresponding
graph, put one membership bit per input one in order. Shorter
tables repeat their last layer. The encoder stores possible
requests without selecting a first successful one. It needs
the graph and these input residues. It never runs the source
queue.

As in [the pilot](../crest_pilot/README.md), use M = max(1,m)
for input length m and pad layer d to M W^d slots at width W.
Let K be the sum of these capacities over the H layers.
The patch length is 694 + 861 (K + m). The backgrounds have
periods 143 and 2. The first high slot i gives the first
`11101` at sites 13 through 17 on tick 11 + 286i and the first
`0011` at sites −2 through 1 on tick 40 + 286i. There is
permanent silence when the source never marks. Either detector
operates on every ordinary tick with no supplied clocks or edits.

The independent [passive reader](../../../Rule30/CompassBellCrestPotentialFrame.lean)
uses [Scope](../crest_scope/README.md) to recover the original
data and age from a finite observation at a live checkpoint.
For each slot use the input one or zero at the root of its
base-W path, carrying its phase pair and e. Each digit selects
a single child from the fixed table. The global phase advances
using r ↦ e + F(r). No earlier source frame is needed.
This readout uses growing windows and external computation.
Neither detector uses the reader.

## A nonlinear example

For `(1010,1,1010,ε)` with phase 3 marked, take L = (0,1,0,3)
and F = (0,0,1,1).
[PotentialExample](../../../Rule30/CompassBellCrestPotentialExample.lean)
proves that no constant slope works even with an arbitrary
marked weight. Each of the following inputs has length two
and population one.

| Tape | e | Source behavior | First upper | First lower |
|---|---|---|---:|---:|
| `01` | 2 | First mark at command 3, generation 2 | 2,871 | 2,900 |
| `10` | 1 | Exactly 2^d ones at every generation d | Never | Never |

Both patches have [148,786 cells](../../../Rule30/CompassBellCrestPotentialSize.lean).
The four tables have 3, 3, 4 and 4 layers.

```sh
lake build Rule30.CompassBellCrestPotentialSize
python -m research compass_bell_crest_potential 01 --backend python
python -m research compass_bell_crest_potential 10 --backend python
python -m unittest discover -s tests -p test_compass_bell_crest_potential.py
```

The finite replay samples every ordinary tick through the installed
slots, recovers live checkpoints and compares with direct source
execution. The infinite implications come from the Lean proofs.
