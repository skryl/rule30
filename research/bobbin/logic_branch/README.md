# All finite phase actions of the five rules

A single word of the [original FIFO](../../../Rule30/ForwardLoomBobbinFifo.lean)
acts on a history of entering cursors. Supply the first cursor to the
word and the second to its children, and continue through the history.
Record the exiting cursor at each sweep. How much simultaneous control
can one word exert over **all** histories of a given length?

At depth `H ≥ 2` there are exactly

    5^(1 + 5^(H−1))

distinct actions. [Branch.exactCode](../../../Rule30/BobbinLogicBranchCode.lean)
gives the bijection in Lean as a surjection onto one digit and a vector
of `5^(H−1)` digits, with equal codes exactly when all actions agree.
The count at depths 0 and 1 is 1 and 5 respectively.

Every action has order dividing `5^(H−⌊H/3⌋)`. At each positive depth
a single orbit attains this period. Thus the [earlier batch
bound](../logic_affine/) is sharp, even if divisibility by an arbitrary
batch size is allowed.

The controller can depend on the depth and may be very large. These are
phase actions. A prescribed child action can leave a different descendant
word from the one used to specify that action. An arbitrary infinite table
or a permanently regenerating control word does not follow.

## Which feedback is free?

Write `d(w)` for the number of 3s and `M(w)` for the number of highs
written, both modulo five. Call the pair the signature of `w`. A cursor
entering at `i` exits at `i + d(w)`. Let `w_i` be the child word generated
at this cursor. There are two identities

    M(w)   = Σ_j d(w_j)
    M(w_i) = M(w) + d(w_(i−1)) − d(w_i).

The first counts a high once as its position ranges through all five
digits. The second follows by counting the child digits 4 and 3, which
increase and decrease the next number of highs. Lowering the entering
cursor by one turns every written 4 into a 3.

[Branch.characterize](../../../Rule30/BobbinLogicBranchCompile.lean)
shows these are the **only** simultaneous restrictions. For arbitrary
specified child words `g_i`, one word with any chosen first shift acts
on all five continuations as prescribed at common child depth at least
two if and only if

    M(g_i) = Σ_j d(g_j) + d(g_(i−1)) − d(g_i)    for every i.

Any two distinct first cursors can therefore receive entirely
independent programs. Every three distinct cursors admit a forbidden
request already at child depth two. Two empty words and a single 0
suffice in a suitable order. For example, on cursors 0, 1, 2 all
three shifts would be zero, so the second identity would make the
masses at 1 and 2 equal.

Choose the root shift and mass. Recursively assign arbitrary increments
to children 0, 1, 2 and 3 at **every** prefix. The first identity fixes
child 4, and the second fixes the five child masses for the next step.
[Branch.feedback](../../../Rule30/BobbinLogicBranchFeedback.lean)
implements the simultaneous table with a literal FIFO word. In particular
an increment can depend arbitrarily on an earlier cursor history ending
in any digit other than 4. There are two root choices of one digit each
and four independent labels for every prefix of length at most `H−2`.
These give `1+5^(H−1)` free digits in total. The code puts each label
at the little-endian base-five address of its prefix followed by one
nonzero digit, reserving index zero for the root mass.

## Why the equations suffice

At finite depth each action has an inverse represented by positive
repetition. Write `t` for digit 3 and `x` for 0. The remaining digits
are conjugates of `x` or a product of two of them. For example, the
word `3 0 3333` acts like 2 at every depth. A word with no first shift
acts by componentwise multiplication of its five child actions.

The main step is [Branch.isolate](../../../Rule30/BobbinLogicBranchIsolate.lean).
A word fixing the first cursor can interchange `xt` and `tx` on
one specified branch while doing nothing on all the others. This
interchange can itself be made trivial in every commutative quotient.
The proof proceeds through a central series of congruences, from no
conditions to equality of actions on every path of the required length.

At each refinement one can already correct the five branches separately
at the preceding congruence. There, replace 0, 1, 2 by `x`, 3 by `t`
and 4 by `xx`. Write the result as `N(r)`. Shift the chosen branch to
index zero. Build two parent words whose approximate child actions at
index `j` are

    U_j = N(j+3) N(j+2)^(−1)
    V_j = N(j+4) N(j)^(−1).

The first is identity on 3 and 4, the second on 1 and 2. At zero
they are `tx^(−1)` and `x`. Centrality makes their commutator
`UVU^(−1)V^(−1)` exact at the next refinement. It does precisely
the required local interchange. The base case is vacuous.

[Branch.series](../../../Rule30/BobbinLogicBranchSeries.lean) constructs
the series directly. At depth `n+1`, compare the difference of two
last-coordinate shifts after the depth-`n` actions agree. Requiring one
fewer successive finite difference to vanish gives a central refinement.
Every function on length-`n` paths vanishes after `5^n` such differences.
The induction uses the fifth difference in the final digit, which is
zero in characteristic five and commutes with every phase action.

The interchange makes each local quotient commutative.
[Branch.powerFive](../../../Rule30/BobbinLogicBranchAbelian.lean)
then makes its exponent divide five by induction on depth. In particular
the five children of `x^5` are the fifth powers of the five digits,
which can all be cancelled independently one level down. The correction
is invisible in the commutative quotient at the parent. Now any two
words with matching signatures admit a local substitution. To finish,
install the required first shifts with rotated copies of `x`. The two
counting identities guarantee matching masses, so all five substitutions
can be made at once.

## Sharp period

The word `0314` visits 25 distinct prefixes before returning to
`002`. The word appearing below this address at the return has 100
highs and signature `(1,4)`, the same as `0314`. A local correction
can thus replace the return action by **any** finite-depth action with
this signature. The correction is supported below `002`, so it is
encountered exactly once during the cycle and preserves the signature
of the parent. [Branch.relay](../../../Rule30/BobbinLogicBranchRelay.lean)
iterates the construction. Three more coordinates buy a factor of 25
in the orbit length. [Branch.sharp](../../../Rule30/BobbinLogicBranchSharp.lean)
establishes the exact divisibility test.

## Reproduce

    python -m research.bobbin.logic_branch.bobbin_logic_branch
    python -m unittest tests.python.bobbin.test_bobbin_logic_branch
    lake build Rule30.BobbinLogicBranch

The Python implementation independently synthesizes **positive** words
at depths one through four. At each layer it conjugates a short seed
word by the two generators, retaining a basis for the new shift vectors
by elimination modulo five. The ranks are 1, 5, 20 and 100. These
finite ranks are checked on the permutations, while the all-depth Lean
proof uses the central series. For the demonstration at depth four
the resulting 51,450-high word is checked on all 625 histories.
