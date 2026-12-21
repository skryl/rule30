# Sharing the first test in deterministic reachability

How much can the [four-call program](ROUTE.md) save when every
vertex has at most one successor? The answer here is one expensive
call per midpoint, at the price of a single test shared by all the
midpoints. The initial cells still contain only constants and direct
copies of edge bits.

[The physical theorem](../../../Rule30/ComplexitySharedGraph.lean)
covers every partial function on N vertices. Pick x and z, then take
d with 2ᵈ ≥ N. It gives two ways of detecting whether the path from x
ever visits z.

* In the explicit prediction problem, a raw cell at a prescribed
  time is the answer. Translate its initial cone to center the output.
* In a separate layout, the fixed word `010100011111001` occurs at
  sites 0 through 14 at some time if and only if the answer is yes.
  A negative instance stays silent forever. This version uses the
  [stationary receiver](../../../Rule30/ComplexityAlarm.lean) with
  its own initialization and fixed periodic backgrounds.

Each experiment runs on one ordinary orbit. Neither requires
detecting a midpoint outside the automaton.

## Why one call is enough

At a doubling, split the path into equal halves. Suppose its midpoint
is y. The ordinary test for a candidate v applies four permutations
in sequence. The first and third are conditional on reaching v in the
left half. The second and fourth are conditional on the right half
succeeding from v. For v different from y, the first and third do
nothing and the second and fourth cancel.

The first permutation is the same for every candidate when enabled.
Put it before the entire list, enabled if the left half has **any**
endpoint. Then visit just the remaining three calls at each candidate.
The [list proof](../../../Rule30/ComplexitySharedProbe.lean) checks
this for every entering register state. If the left half dies there
is no initial action, and every triple is the identity.

The [compiler](../../../Rule30/ComplexitySharedProgram.lean)
recursively evaluates the existence test too. At a leaf, it visits
all destinations in the relevant row. At most one can be true.
If every row is total the compiler instead uses one fixed ten-command
word for the initial action. For the graph problem, z is always
replaced by a constant self-loop, so only the other rows need to be
total for that optimization. The layer-by-layer version allows the
transition table to change at each step.

## Exact costs

A unit is ten commands. Let U count units to ask for a particular
destination and D count units to ask if any destination exists.
The [size proof](../../../Rule30/ComplexitySharedSize.lean) and
[recurrence proof](../../../Rule30/ComplexitySharedCost.lean) give

```text
U₀ = 1                        D₀ = N
Uᵢ₊₁ = Dᵢ + 3N Uᵢ             Dᵢ₊₁ = Dᵢ + N(Uᵢ + 2Dᵢ)
(N + 1) Uᵈ + N(2N)ᵈ = 2N(3N + 1)ᵈ + (2N)ᵈ
```

Here Uᵈ denotes U at depth d. In particular Uᵈ ≤ 2(3N + 1)ᵈ.
For total transitions the corresponding cost is the sum of (3N)ʲ
for 0 ≤ j ≤ d. One last zero command gives a single timed answer,
so the tick is **6,792 + 67,800 times the unit count**.

| N | d | Four calls | Shared, partial | Shared, total |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 8 | 8 | 7 |
| 3 | 2 | 144 | 132 | 91 |
| 16 | 4 | 16,777,216 | 9,926,176 | 5,421,361 |

The [address map](../../../Rule30/ComplexitySharedAddress.lean)
can select one pin directly by following a single descent through
the program. This is useful for constructing the row and checking
its dependence on the graph. The full row still has quasipolynomial
size at d = ⌈log₂ N⌉. Thus the reduction does **not** establish
L-hardness for explicit prediction. Supplying an address function
as the input would change the prediction problem.

## Reproducing the experiments

```sh
lake build Rule30.ComplexitySharedGraph Rule30.ComplexitySharedCost
make orbit_fast
python3 -m research.general.complexity.shared --total
python3 -m research.general.complexity.shared --total --alarm
python3 -m research.general.complexity.shared --total --three
python3 -m research.general.complexity.shared --three
RULE30_SHARED=1 python3 -m unittest tests.python.general.test_complexity_shared
```

For N = 2 with total nontarget rows, AVX-512 gives a high at
site −199,249 at tick 481,392 for 0 → 1, and a low for 0 → 0.
The stationary layout first matches at tick 1,394,638 on 0 → 1.
The 0 → 0 replay found no match through 1,394,686. Lean supplies
the statement for the entire future.

For N = 3 the total version uses 911 commands. AVX-512 returns
a high on 0 → 1 → 2 and a low on 0 → 1 → 0 at the same site
−2,556,289 and tick 6,176,592. The [tests](../../../tests/python/general/test_complexity_shared.py)
also check all partial functions on two and three vertices,
changing layers in each of the six modes, and individual pin queries
in programs too large to materialize.

For the partial case on three vertices the same path to 2 gives a
high at site −3,706,749 and tick 8,956,392. Removing the outgoing
edge of 1 gives a low at that same time and site in the AVX-512 replay.
