# Balanced reachability for bounded two-counter halting

`Rule30.TwoReach` builds a Boolean formula from the number M of labels,
start label q and finite horizon H alone. It accepts exactly when the
given ordinary two-counter table on natural inputs X,Y halts by H. The
program and both counters enter only through the valuation of individual
queries from [the path verifier](DOUBLE_LIVE_PATHS.md). In particular,
no predicate of both inputs, simulated control choice or computed halt
date appears in a literal.

## Exact graph

A vertex contains a label and displacements `dx,dy ∈ [−H,H]` from the
two unknown inputs. There are `V = M(2H+1)^2` vertices. For each proposed
one-step transition, test the displacement change, a single table flag
and the appropriate comparison of X or Y with a literal threshold. HALT
has a self-loop.

For a segment of n steps, use vertex equality at n=0 and the one-step
test at n=1. Otherwise, split into lengths `i = floor(n/2)` and `n−i`.
For each intermediate vertex c take the AND of the two segment tests.
OR over all c using a balanced tree. The final formula takes a balanced
OR over endpoints b of the H-step segment from `(q,0,0)` to b together
with the HALT bit at b. Every OR is implemented by a tree of binary ANDs
over negated leaves followed by a single outer negation.

`Reach.endpoint` proves the segment test accepts precisely the unique
actual endpoint whenever its start represents a legal source state and
the remaining horizon suffices. Hypothetical vertices outside the
nonnegative counter quadrant do not introduce extra accepting paths.
`Reach.correct` uses the HALT self-loop to convert the exact endpoint
into the bounded halting answer.

## Resources

Write L for floor log base two with `L(0)=0`. Binary rank counts only
AND levels. `Reach.size` and `Reach.rank_size` prove

    depth ≤ 6 + (L(H)+2)(L(V)+4)
    rank  ≤ 4 + (L(H)+2)(L(V)+2).

Together with the width-five compiler in `Rule30.TwoBarringtonMachine`,
the command count plus two is bounded by 13 times four to the rank bound.
This is quasipolynomial in the graph dimensions. The physical detector
has one possible alarm date. The horizon still enters the installation.

## Reproduction

`two_reach.py` uses the same balanced padding as Lean. It shares repeated
subformulas in memory. The command bound above counts the fully expanded
tree. Optional `trim` removes constant branches and double negations
without inspecting the valuation.

```python
from double_live_grid import Instruction
from two_reach import formula, trim, evaluate, bounds, depth, rank

program = Instruction("decX", 0, 1), Instruction("halt")
f = formula(2, 0, 2)
assert (depth(f), rank(f)) == (24, 18)
assert bounds(2, 2) == (33, 25)
assert evaluate(program, 1, 0, trim(f))
assert not evaluate(program, 2, 0, trim(f))
```

Run `python3 -m unittest discover -s tests -p test_two_reach.py`
to check every two-label table at one step with all zero/positive input
combinations, then test repeated steps with very large inputs.
