# The stationary clock compares two unbounded operands

Import `Rule30.ForwardLoomPivotSimulation`. In
`Rule30.ForwardLoom.Pivot`, the physical break at site 2 depends
on both a variable number of earlier appends and a separate raw
middle block. There is one total opening date, one receiver, one
empty-cell calibration and one raw period for the entire length.

## The triangular promise

Use the same cyclic tag program (10, ε, ε, 01) and the same
stationary column as [Spark](FORWARD_LOOM_SPARK.md). Put U = 10,
V = 01. For n ≥ 0 let B = 2^n and N = 60B. Choose 0 ≤ j ≤ i ≤ n.
Set k_i = 8B + 2^i and q_i = 6B − 3·2^i.

| Segment | Raw symbols | Chosen by |
| --- | --- | --- |
| Prefix W | q_i blocks 0pq1 with p and q free | i and free bits |
| Middle | U^(2k_j) V^(18B−2k_j) | j |
| End | V^(6·2^i) | i |

The middle has fixed length 36B. Every prefix block actually writes
V. After the prefix the tape is U^(2k_j) V^(3k_i−2k_j). On j = i
it first drains at command I = 120B − 8, since k_i has exactly two
high bits. On j < i the count pair stays inside the invariant from
Spark and writes continue forever. Nothing is asserted on j > i.

The two operands can reverse the result separately. Holding the
outer segments fixed at i, changing the middle from i to j < i
prevents the halt. Holding that middle at j, replacing the outer
segments by those for j restores it. The number of alternatives
per length grows without bound. A separating automaton would need
distinct transition functions for all n+1 middle words at that
length. See `loaded`, `digits`, `duration`, `first`, `permanent`,
`classification`, `nonregular` and `hardPhysical`.

## What the setup knows

The external installer reads n from the length and i from the
initial four-bit block count. It uses no j parser. `operands`
separates the two inputs explicitly. Given i, the first stage
chooses a clock origin and stride. The second stage advances the
upper row by the raw rank of the middle in those strides. This is
ordinary Rule 30 evolution. The common Flare opening is then
installed below the retained upper ray. Finally the prefix selects
an ordinary moving frame. The two operands enter this recipe at
separate stages. The lower inverse installation can depend on the
resulting upper trajectory.

In strobe units write A for the suffix rank shifted above the
prefix in the matched word W followed by middle i and end i.
Write R for the corresponding rank of the actual suffix.
These are `anchor` and `rank`. Set C = 2^(3I+4). The phase
translation uses the two nonnegative advances C−A and R. The
last moving frame advances the mounted board by A + launch(0,W)
strobes. Their sum is C plus the initial launch of the actual
raw word. No direct equality or order test enters the installer.
A single age-zero reader recovers the raw word. See `aligned`,
`original`, `reverse`, `faithful` and `linked`.

[Dial](FORWARD_LOOM_DIAL.md) chooses one common multiplier M from
all strict pairs. Their sampling dates have distinct dyadic orders

    168B − 36·2^i + 12·2^j + 1.

This formula is strictly increasing in j at fixed i and strictly
separated between consecutive valid i in descending order.
The multiplier is one modulo sixteen and zero modulo 143. See
`logical`, `physical`, `rowOrder`, `colOrder`, `clear` and `chosen`.

## Actual rhythm and causal tests

Put T = 16M · 2^(3I) and D = 16M (A + launch(0,W)).
All the matched inputs are moving frames of the same board,
including those with different numbers of earlier writes.
Their contact sites and dates are pairwise distinct by `distinct`.

| Quantity | Value |
| --- | --- |
| Contact tick | T − D |
| Site | 159 + 104T − D |
| First missing high on equality | 314 + 209T − 3D |
| First spatial 0011 | 315 + 209T − 3D |

Site 2 repeats 01111011111 through the tick before the first
missing high. Every strict inequality has this least period for
all time. There is no deadline or phase input to the observer.
See `correct`, `date`, `periodic`, `word`, `raw`, `history`,
`genuine` and `initialized`. The positive contact is the very
cell of the true empty parse. A separate flip there removes
all empty parses and restores the stationary rhythm permanently
by `one`, `erased` and `veto`. On strict inequalities `crossing`
puts the opening inside a real wait after the whole original
input and all the V tokens written by the prefix. The misleading
singleton 1 there has an unaligned address by `ghost` and
`unaligned`.

The fixed site is physical. The prepared circuit knows the
positive command count I and uses the matched suffix for its first
operand phase. The moving parser and launch schedule remain
external. This comparison is limited to the triangular promise.
