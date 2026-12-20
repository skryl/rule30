# Solving a shared-word equation on all finite phase histories

Suppose a controller has two copies of the same unknown word X and
some fixed instructions between them. Can we make it respond exactly
like another controller containing one copy of X? For example,

    40 X 2 X  =  X 310.

The digits are high residues in the original five-rule Bobbin source.
Equality here asks for the same outgoing phases for **every** sequence
of entering phases of a given length. At depth four, the example
demands simultaneous agreement on 625 histories.

**At any prescribed finite depth the answer is yes whenever the two
numbers of occurrences of X differ modulo five.** The fixed words can
be arbitrary. The action of the solution is unique at that depth, and
all deeper solutions agree with it on shorter histories. Equality of
actions leaves the actual descendant words unconstrained.

[Solver.solve, unique and coherent](../../../Rule30/BobbinLogicReturnNormalSolve.lean)
prove these assertions in Lean. Taking the right side to be a constant
gives another useful consequence. A fixed controller that repeats the
same unknown X in r slots, with r nonzero modulo five, permutes the set
of realizable phase tables at each depth. Its outputs can realize every
table in that set, and equality of the output actions detects equality
of the actions of X. This last equivalence holds at all depths together.

## Computing the word

Let P and Q be the two templates and n the observation depth. Write
a and b for their respective numbers of slots. Start X empty. Take
d to be the cube of the residue of a−b in 1 through 4. Thus
d(a−b) equals one modulo five. Repeatedly form

    E = P(X)^(5^n−1) Q(X)
    X ← X E^d.

Powers here mean concatenating copies. An ordinary segment repeated
5^n times fixes every n-phase history, so E acts as the current error
from P to Q. The construction needs no inverse letters. At most
(5^n−1)/4 corrections suffice.

At each step of the [central series](../../../Rule30/BobbinLogicBranchSeries.lean),
suppose P and Q agree at the present resolution. At the next resolution
E commutes with every other segment and E^5 acts trivially. Thus
inserting E^d after each X in P has the same effect as appending E^(da)
once at the end. For Q the exponent is db. The one extra E converts P
to Q. This gains one resolution, and there are 5^j resolutions for
each new phase coordinate j+1.
[Counting the layers](../../../Rule30/BobbinLogicReturnNormalSeries.lean)
and [moving the corrections](../../../Rule30/BobbinLogicReturnNormalTemplate.lean)
give the formal details.

For uniqueness take two solutions X and Y that agree at one resolution.
Write Y as X followed by a correction. Again it commutes at the next
resolution and its fifth power disappears there. Its a-th and b-th powers
must have equal actions. Since a−b is invertible modulo five, the
correction disappears at this resolution too.

## What can fail at infinite depth

The equation X = U X X has finite-depth solutions for every U.
If U emits at least one high on its first sweep, **no one finite X
works at all depths**. Cancelling the final X would make U X act
trivially. The [infinite order theorem](../logic_energy/README.md)
forbids this for every productive word.

In fact the minimum mass of a solution must then grow beyond every
bound. Mass counts highs produced on one sweep. Write M for the sum of
the masses of U and X. Any depth n solution to this example satisfies

    n < (36j + 35) M + 2     whenever M < 5^j.

[Solver.finite_iff and twice.bound](../../../Rule30/BobbinLogicReturnNormalLimit.lean)
also give a general test. For any two templates in the theorem, a
single finite word works at every depth exactly when the minimum masses
of representatives of their solution tables are uniformly bounded.
Every mass-m word has an equivalent representative of length at most
5m+4. A finite list of failed candidates can be eliminated together by
taking a sufficiently deep test.

## Arbitrary changes at multiple sites

There is also a necessary congruence without assuming a regular equation.
Suppose the two sides differ by replacing runs of the same productive
unit U at corresponding places, preserving all other words. If their
actions agree at every depth then the sums of their run lengths,
measured in copies of U, agree modulo five.

[Leading.required](../../../Rule30/BobbinLogicReturnNormalInsert.lean)
checks the first depth where U acts nontrivially. At that level each
copy contributes a shift on the last phase, depending on earlier phases.
[The difference argument](../../../Rule30/BobbinLogicReturnNormalLeading.lean)
shows that a linear combination of these shifts, transported through the
intervening words, cannot vanish unless its total coefficient is zero.
Each transported last-coordinate translation commutes with taking a
difference in that coordinate. Five successive differences vanish, so
we can remove one coordinate at a time, ending with the scalar statement.

For example inserting one extra U at each of four arbitrary places
necessarily changes the action. With five extra copies this test alone
is inconclusive. A common divisor of
all the local changes can be absorbed into U by using a larger repeated
unit and leaving each common remainder in the fixed material.

## Replay

```sh
lake build Rule30.BobbinLogicReturnNormalLimit
python -m research.bobbin.logic_return.bobbin_logic_return_solver 40X2X X310 --depth 4
python -m research.bobbin.logic_return.bobbin_logic_return_solver 4XX X --depth 5
python -m unittest tests.python.bobbin.test_bobbin_logic_return_solver
```

The [replay](bobbin_logic_return_solver.py) uses permutation tables
for the phase checks and shared concatenations for the actual word.
It stops at the first success. For the first example this takes
15 corrections. A literal expansion has about 4.27 × 10^46 highs.
The tests replay all 625 histories on the compressed word through an
independent FIFO sweep implementation. For the second example one
correction gives 3,124 copies of 4. These are examples of finite
solutions, with no assertion of shortest length.

The tests compare hypothetical entering phases on a source segment.
Neither the solver nor the example supplies a reusable program on one
Rule 30 orbit or an intrinsic halt signal.
