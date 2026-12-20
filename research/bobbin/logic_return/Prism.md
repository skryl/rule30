# Can three changing words keep both stacks running?

A synchronized call has a divider on the left, a middle word and
a multiplier on the right. It may change **all three words** before
the next call. The middle may supply any share of the new digit
from zero to four. The two cursor paths are free and each call may
last a different number of sweeps.

A [native graph search](fold_prism.cpp) finds **no repeatable
sequence** within the bounds below, over all numbers of calls and
sweeps. This is a restriction on a particular representation in the
original five-rule source. It leaves open wider or differently
encoded units and controllers. The graph enumeration is native.
[Lean](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrism.lean)
proves the underlying transition equations.

## The three simultaneous tasks

On one data call let U, M and V be the current active unit, middle
and passive unit. Use B, N and Z for their successors. The cursors
entering U form a path X. M transmits the path P to V.

| Incoming | Input word | Outgoing | Required output |
| --- | --- | --- | --- |
| X | U⁵ | X | B |
| X | M | P | N followed by a copies of Z |
| P | V | P | Z⁵ |

Here 0 ≤ a ≤ 4. A terminal could supply the remaining copies. All
three outputs use [one-sweep equality](Fold.md), so the choice of
literal spelling is free. There are no requirements on a terminal
word, the disappearance of the leading digit or the empty-stack
path. One successful cycle of these three rows would still need
those additional checks.

Write the profile of a word for its outgoing cursor and emitted
highs at cursor zero. Its mass is the number of those highs.
Entering cursor p adds p modulo five to every emitted residue.
The mass bounds apply to the profiles during the entire call.

* The active unit has nonzero displacement at each call boundary.
  Its first step processes **five** copies, including their
  accumulating shifts. The passive unit has zero displacement.
  Each call has at least two sweeps.
* Each population follows the
  [pulse graph](tail_pulse.hpp) through mass 30, with a neutral
  mass-one profile between consecutive division events and another
  between consecutive multiplications. These visits may occur at
  different times. The initial expanded active row counts towards
  30. The final five copies of the passive profile may be reduced
  to one at a boundary.
* M stays nonempty in normalized form through mass 8. A boundary
  output may be larger if removing its deposit leaves a middle of
  mass at most 8.

For comparison, the [81-sweep divider](Ages.md) reaches mass 30
on its zero path and 69 on its one path. Both visit neutral mass
one. The [fixed family scan](Infer.md) covers both of these paths
under a different bound. This graph search allows new phase paths
and measures sizes throughout.

## Why a finite graph can test unbounded lengths

[Prism.transfer](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrism.lean)
proves that the three rows are equivalent to transitions of their
profiles, including the final deposit. Suppose the leading residues
of the three profiles are i, j and k. Subtract each leading residue
from its own word. If the shifted middle starts at c, the other
two rows start at c + (i − j) and c + (k − j + q), where q is the
middle's cursor shift. All arithmetic is modulo five.
`Prism.relative` proves these phase relations. This lets us build
two graphs separately.

1. Pair each active profile with a middle and their relative phase.
   Mark every edge reaching the next nonzero active displacement.
   At that boundary permit any nonempty prefix of the new middle
   profile within the size limit.
2. Pair each passive profile with a middle and their relative phase.
   Mark the edge completing five copies of Z. Check that removing
   a copies of the appropriately shifted Z at this edge leaves
   exactly the next middle profile.
3. In each graph keep transitions within strongly connected
   components containing a mark. Any repeating sequence of calls
   projects to such a component on each side. A visit to a neutral
   one-letter profile lets the search start at the singleton on
   each side independently.
4. Match boundary edges having the same old middle, chosen c and
   new middle. Require them to admit 16 matching steps in each
   direction. This only discards edges unable to participate in a
   cycle. Any cycle, however short, could be repeated to pass.
5. From all surviving boundary targets search forward, and from
   all surviving boundary sources search backward, allowing only
   ordinary transitions in between. Stop when either frontier is
   exhausted or they meet. No meeting means that no two boundaries
   in a cycle could be consecutive.

A finite graph permitting arbitrarily many boundary events would
necessarily have a cycle containing such an event. Hence failure
of the final connection excludes arbitrarily many calls within the
specified bounds, even if word choices depend on data.

## Reproduction

```sh
cd research/bobbin/logic_return
g++ -std=c++17 -O3 -march=native fold_prism.cpp -o /tmp/prism
/tmp/prism 30 8
/tmp/prism 25 4 --control
cd ../../..
python -m unittest tests.python.bobbin.test_bobbin_logic_return_fold_prism
lake build Rule30.BobbinLogicReturnCallsAgesDirectPrism
```

| At bounds 30 and 8 | Active | Passive |
| --- | ---: | ---: |
| Reached states | 5,969,459 | 6,809,776 |
| States in components containing a boundary | 2,304,782 | 2,490,021 |
| Boundary edges in those components | 264,131 | 174,374 |

Of 1,733,701 matched boundary pairs, 3,627 extend 16 sweeps
forward, and 595 extend that far in both directions. There is no
ordinary path between the two sets of endpoints. The positive
control pairs the active graph with itself at smaller bounds.
It finds a connection as expected. A positive answer only
establishes reachability between two surviving boundaries.
