# Balanced reachability for bounded two-counter halting

`Rule30.TwoReach` builds a Boolean formula from the number M of labels,
start label q and finite horizon H alone. It accepts exactly when the
given ordinary two-counter table on natural inputs X,Y halts by H. The
program and both counters enter only through the valuation of individual
queries from [the path verifier](../../double/live_paths/README.md). In particular,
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
from research.double.live_grid.double_live_grid import Instruction
from research.two_reach.overview.two_reach import formula, trim, evaluate, bounds, depth, rank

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

## Local midpoint intersections

`Rule30.TwoReachLocalMachine` uses a smaller formula. In any segment
of length n, let i and j be the floor and ceiling halves. Its midpoint
can only be within Manhattan distance i of the start, and within j
of the target if fixed. Enumerate only this intersection, retaining
every label at each displacement. For the final HALT test there is no
fixed target, so use the forward ball alone and test the final label
directly at the last step. This avoids a separate OR over all H-step
endpoints. `Reach.trim_spec` also proves that folding constants and
eliminating double negations preserves meaning and cannot raise rank
or ordinary depth.

Put `k = ceil(log₂ H)`, taking k=0 for H≤1, and `e = L(M)`.
`Reach.Local.size` and `Reach.Local.rank_size` give

    depth ≤ e+10+k(e+k+7)
    rank  ≤ e+6 +k(e+k+5).

The leading squared-logarithm term in rank has coefficient one here.
The earlier full grid has coefficient two.

## Exploiting determinism on the five-state packet

`Rule30.TwoReachUniqueMachine` compiles the local recurrence directly.
At most one outgoing move can pass, at most one next label can pass,
and only one midpoint can satisfy a given first half. The uniqueness
proof covers **all** displacements, even inside a wrong guess where a
counter would be negative. For the purpose of choosing an outgoing
edge at such a vertex, clamping to zero preserves its positivity test.
The semantic proof for actual source states stays unchanged.

Each pin script effects a selected five-cycle on true and the identity
on false, for every starting packet. To implement a disjoint OR,
concatenate the scripts targeting the same cycle. Every false term
leaves the packet unchanged. The one possible true term turns it once.
Only conjunctions need the four calls of a commutator. This works for
valuations arising from an instruction table and two natural inputs.
Arbitrary inconsistent assignments to the table flags need not obey
exclusivity.

`Reach.Unique.length_bound` budgets 400M pins for a single step and
multiplies by at most `4M(2·2^r+1)^2` at split level r, starting at
r=0. `Reach.Unique.closed` bounds the total number of pins by

    400M (36M)^k 2^(k(k−1)).

One additional command selects the requested polarity. For C total
commands, the uniform installation has extent `N = 2049(3C+106)`,
start −66N, width 72N+8 and sole possible alarm date 13N+4.
`Machine.request` and `request_bit` place the request at site 6N−1.
Changing it affects only that initial cell. Each occurrence of a
literal is present at tick 39i, site 6N−1−18i for its one-based pin
index i by `Machine.literal`. The inverse loader may mix those pins
on the initial row.

The following are exact command counts including the request for two
labels, starting at label zero. Python computes them without expanding
the full scripts.

| H | Local formula + general compiler | Disjoint compiler |
|---|---:|---:|
| 0 | 11 | 11 |
| 1 | 13,041 | 571 |
| 2 | 3,563,615 | 11,341 |
| 3 | 969,381,455 | 222,841 |
| 4 | 5,601,337,695 | 597,581 |
| 5 | 1,520,000,572,415 | 11,696,981 |
| 6 | 5,992,987,835,919 | 22,893,981 |
| 7 | 34,600,006,450,487 | 60,700,481 |

For H=2 the original full-grid formula before trimming needs
27,801,648,795 commands. The reduction uses only geometry and
determinism. The script is independent of every actual table entry
and both input values.

```python
from research.double.live_grid.double_live_grid import Instruction, State
from research.two_reach.overview.two_reach_unique import commands
from research.two_feedback.five.two_feedback_five import replay

p = Instruction("decX", 0, 1), Instruction("halt")
for x in (0, 1):
    w = tuple(commands(p, State(0, x, 99), 1))
    r = replay(w)
    assert len(w) == 571 and r.commands == w
    assert r.hits == ((51315,) if x == 0 else ())
```

This uninterrupted replay uses the compact checked guard. The theorem
`Reach.Unique.Machine.pulse` covers every tick with the uniform guard.
Run `python3 -m unittest discover -s tests -p 'test_two_reach*.py'`
for both formula compilers, disjoint execution, polarity edits and
the physical replay. The asymptotic cost remains quasipolynomial, and
each horizon still requires a separate installation.
