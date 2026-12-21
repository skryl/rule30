# Count paths modulo two on a single Rule 30 orbit

One ordinary output cell reports whether **an odd number of paths**
connects two specified vertices in a layered graph. Each initial bit
is fixed or equals one edge bit. A path arriving by two different
routes contributes twice and cancels. A deterministic graph, with
at most one outgoing edge per vertex at each step, has zero or one
path, so this same construction also computes deterministic reachability.

The [Lean theorem](../../../Rule30/ComplexityParityWalk.lean) covers
arbitrary width N ≥ 1, arbitrary endpoints, and any number of layers
L = 2ᵈ of edges. It allows the same input bit in several layers and
fixed entries in the matrices. The answer is at the center after

    6,792 + 67,800 (6N)ᵈ ticks.

The row can be clipped to 2t+1 cells at tick t. For N and L polynomial
in a problem size n this gives at most 2 to the power O(log² n).
This is a quasipolynomial physical simulation. Lowering it to
polynomial cost remains open.

## Why this reaches another problem in the complexity ladder

Define the **input to the prediction problem** to be the explicit
list of edge matrices and the two endpoints. This determines the
whole Rule 30 experiment, including its tick and its initial row.
For this representation the question is ⊕L-complete under logspace
reductions. Here ⊕L consists of languages decided by the parity
of the accepting paths of polynomial-time nondeterministic logspace
machines.

* For membership, guess the next vertex once per layer, rejecting
  out-of-range choices and absent edges. Fixed-width binary guesses
  give exactly one branch per path. Keep a layer number and a vertex,
  and accept only at the requested endpoint.
* For hardness, write the polynomially many configurations of a
  logspace machine at each step. Insert a distinct intermediate
  vertex for each transition choice so two choices reaching the
  same configuration still count twice. Give each accepted branch
  one deterministic continuation to the single final target, and
  reject the others. Add identity layers to the next power of two.
  A logspace transducer can emit these edges by testing one transition
  at a time. This preserves the number of accepting computations.

The deterministic restriction with at most one successor is L-complete
by the same configuration construction. Deterministic reachability
cannot have even positive multiplicity. For general reachability use
the [OR-based construction](REACH.md), which also handles cycles.
The usual hardness claims for a predictor receiving an **explicit
binary row** require a polynomial-size reduction. The graph input
keeps the physical expansion implicit. The Lean files prove the
counting identity, physical dynamics and cost. The complexity-class
interpretation is the separate argument above.

## Six visits for a product

Work with the five-state [literal command](POSITIVE.md). An internal
result of zero acts as the identity permutation. A result of one
exchanges two disjoint pairs, leaving the fifth state alone. There
are fifteen choices of the two pairs. Each exchange undoes itself.

1. To add two results modulo two, concatenate their programs with
   the same choice of pairs. Two true results cancel.
2. To multiply x and y, alternate three calls to x with three calls
   to y. Change the choice of pairs at each call. For example, to
   exchange (1,2) and (3,4) on true, use the following six actions.
   Each digit string lists the destinations of states 0 through 4.

| Call | x | y | x | y | x | y |
| --- | --- | --- | --- | --- | --- | --- |
| On true | 42130 | 31402 | 24031 | 41320 | 10432 | 21043 |

Each triple on its own cancels exactly. When both inputs are true
the six actions compose to 02143. [All fifteen tables](../../../Rule30/ComplexityParityData.lean)
are checked on all input values and every starting state. Ten
individual commands suffice for each edge test, with the edge bit
copied twice. A final constant command returns state 2 to itself
precisely for an odd path count.

To cover 2L edges, sum over candidate midpoints. For each midpoint,
multiply the number of paths in the first L layers by the number
in the last L layers. Each path has exactly one midpoint. The
[program composition](../../../Rule30/ComplexityParityProgram.lean)
therefore needs 6N child visits per doubling, without a separate
reduction tree for the sum. Starting from ten commands gives
10(6N)ᵈ + 1 commands including the last constant.

## Raw replay

The [address theorem](../../../Rule30/ComplexityParityAddress.lean) and its
[executable version](parity.py) divide a command index into
successive digits in radix 6N and a last digit in radix ten. Each
digit chooses a midpoint, a half and a new permutation. This selects
one edge or a constant without examining the graph. The first and
last vertices update as the address is read.

```sh
make orbit_fast
python3 -m research.general.complexity.parity
python3 -m unittest tests.python.general.test_complexity_parity
lake build Rule30.ComplexityParityAddress
```

In the example the first layer connects vertex 0 to both 0 and 1.
The second layer always connects 0 to 1. Adding the edge from 1 to
1 makes two paths to the final vertex. On AVX-512 the cell at site
−339,549 at tick 820,392 changed from 1 to 0. Translating the row
places the answer at the center. Both runs evolve the starting bits
directly, without an external counter or a change to the running row.

The [stationary alarm](ROUTE.md#a-stationary-alarm) removes the
final fixed command and uses a 15-cell word at the origin to
signal an odd number of paths. An even count stays silent forever.
