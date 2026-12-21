# Can a path reach its destination?

Start with a directed graph on N = 2^k vertices. Choose endpoints s and z.
One Rule 30 cell eventually answers whether a path of **any length**
leads from s to z. Each cell in the initial row is either a constant or
a copy of one edge bit. All other cells are zero. The starting row and
the running time can be large.

[Lean checks the complete reduction](../../../Rule30/ComplexityReachAddress.lean)
down to the single central bit. The number of ticks for r rounds is

    T = 12 + 122,040 (4N²)^r.

The explicit row uses 2T+1 cells. The answer covers paths of length at
most 2^r. Taking r = k suffices even for unrestricted paths. The cost is
then quasipolynomial in N. A polynomial bound would require a different
construction or a substantial improvement.

## One example

Compare the following graphs, with the same starting layout and endpoints.

~~~text
0 → 1 → 3          0 → 1     2 → 3
0 reaches 3        0 cannot reach 3
~~~

The first graph has edges (0,1) and (1,3). The second has edges (0,1)
and (2,3). There are four vertices in both. In one round the machine
checks all ways of choosing the vertex in the middle. At tick 7,810,572
the center bit is 1 for the first graph and 0 for the second. Two rounds
would also cover paths with three edges, at a cost of 499,875,852 ticks.

Both one-round examples were replayed with the AVX-512 runner on
15,621,145 initial cells. The first center bit was 1 and the second
was 0. The longer example was checked at the instruction level.
The proof covers the physical result for any number of rounds.

## How one orbit does the work

1. A leaf asks whether two vertices are equal or a directed edge
   connects them. An equal pair gets the constant 1. This allows a
   path to use fewer edges than the maximum.
2. A round tests both halves of a path with an AND. The midpoint can
   be any of the N vertices, so a balanced tree of OR gates combines
   the N alternatives. The round adds k+1 levels of Boolean gates.
3. [The gate compiler](../../../Rule30/ComplexityGate.lean) issues four
   visits to the two children of each gate. To negate a subtree it
   switches between two modes of the same five-state machine. This
   keeps AND and OR at one level each. A leaf visit uses 18 commands,
   each lasting 6,780 ticks. A fixed startup accounts for 12 more.
4. The entire program runs in one row. The only observation is the
   center bit at the scheduled tick. There is no graph search, pointer
   following, or gate evaluation by the observer.

The [walk proof](../../../Rule30/ComplexityWalk.lean) removes repeated
vertices, proves the resulting length bound, and splits a path into
two bounded halves. The [squaring proof](../../../Rule30/ComplexityReach.lean)
checks all possible midpoints, arbitrary edge matrices and both
endpoints. This includes directed cycles, self-loops and a single vertex.

## How to prepare a cell without searching the graph

The [address algorithm](reach.py) takes the number of vertices, source,
target and cell index. It has no access to the edge values. A fixed
division selects the command field and the operand position inside it.
For a command, read one base-four digit per Boolean level. The low bit
selects a child. Both bits update the 90-mode control. Each group of
k+1 digits determines a midpoint and then which half of the walk to
follow. When the last group ends, either two vertices name one input
edge or their equality supplies a constant.

This takes O(r(k+1)) table transitions, with O(k) bits of local endpoint
storage. The Lean theorem `Reach.direct` shows that following one path
gives the same physical result as building the whole formula. The
Python implementation also permits a single-cell lookup on enormous
layouts. It never needs to build the other commands for a lookup.

## What this gives on the complexity ladder

* **Functional graphs and L.** If each vertex has at most one successor,
  deterministic logspace suffices to follow the path with a counter.
  Configurations of a deterministic logspace decider form just such a
  graph. Add an accepting sink and pad with isolated vertices.
* **Directed graphs and NL.** A nondeterministic logspace machine can
  guess a path of at most N steps. Conversely, a nondeterministic
  logspace machine has polynomially many configurations. An accepting
  computation is a path to its accepting sink.
* **Resource distinction.** On input consisting of the adjacency
  matrix and endpoints, predicting this particular implicitly specified
  row is therefore NL-complete, or L-complete on functional instances.
  For hardness one may use the standard reductions by local configuration
  transitions. The classification uses the graph description as the
  input. Printing the explicit Rule 30 row at this scale needs more
  than polynomial output length. The [ordinary prediction lower
  bound](UNIFORM.md) remains NC¹-hardness.

The two graph arguments are standard complexity theory. Lean verifies
the mathematical equivalence and the exact physical cost. The finite
clock does not detect the halting of an unbounded computation.

## Reproduce

~~~sh
lake build Rule30.ComplexityReachAddress
make orbit_fast
python3 -m unittest tests.python.general.test_complexity_reach
python3 -m research.general.complexity.reach 2 0 3 0,1 1,2 2,3
python3 -m research.general.complexity.reach 2 0 3 0,1 1,3 --rounds 1 --physical
python3 -m research.general.complexity.reach 2 0 3 0,1 2,3 --rounds 1 --physical
python3 -m research.general.complexity.reach 30 0 1073741823 --lookup 3030
~~~

The default executes the five-state command stream. The physical option
uses the Rule 30 runner for every tick and can take several minutes.
