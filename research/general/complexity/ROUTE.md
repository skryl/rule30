# Faster deterministic reachability

Follow edges from x in a directed graph in which every vertex has at
most one outgoing edge. Does the path visit z? The path can enter
a cycle, end at a dead end, or start at z. The [Lean theorem](../../../Rule30/ComplexityRouteFunctional.lean)
gives one ordinary Rule 30 answer for all such graphs of any fixed
size. Only copies of adjacency bits and constants go into the initial
row. The address of each copy is independent of the graph.

For N vertices, choose d with 2ᵈ ≥ N. After **6,792 + 67,800 (4N)ᵈ**
ticks the center cell is high if and only if z is reachable from x.
Take the least such d to minimize the time. The physical size and
runtime are quasipolynomial. With the graph as input, this family
gives an L-complete problem under the usual weak reductions for
deterministic reachability. Computing every wire does not require
first solving reachability. For L-hardness of explicit prediction we
still need to reduce the physical cost to polynomial.

The [shared test](SHARED.md) saves a recursive call at each
midpoint by first asking whether the left half has any endpoint.
Both the timed cell and the stationary receiver work with that version.

## What changes with a unique successor?

Divide a path into two halves and try every intermediate vertex y.
The path starting at x has at most one position after the first
half. Only that midpoint can give a successful pair of paths. If
the computation stopped earlier, every candidate fails.

The [product compiler](../../../Rule30/ComplexityRouteProduct.lean)
takes time-dependent transition matrices, including partial functions.
For reachability, replace the outgoing row at z with the single
self-loop z → z. Once the path arrives it can stay there indefinitely.
This costs no work on the graph. All the bits of that row are
constants. Every other row is copied unchanged. [Cycle deletion](../../../Rule30/ComplexityWalk.lean)
shows that a successful path can already reach the target within N
steps.

A successful test performs a particular five-cycle, a permutation
that moves every state. A failed test changes nothing. To require
both halves, alternate four calls. The second pair undoes the actions
of the first pair when either test was false. When both are true,
the actions fail to commute and leave the desired five-cycle.
[Six choices of the cycle](../../../Rule30/ComplexityRouteData.lean)
suffice for this construction. A single edge costs ten commands
including four unchanged copies of its bit.

Concatenate all midpoint programs. At most one pair succeeds, so
[the concatenation](../../../Rule30/ComplexityRouteList.lean)
gives exactly the five-cycle for success, or the identity if every
pair failed. A final constant command converts that distinction to
the physical output. This reasoning would be invalid if several
different midpoints could succeed.

| Problem on N states | Child visits per doubling | Output |
| --- | ---: | --- |
| Partial functions | 4N | Destination reached |
| [Paths modulo two](PARITY.md) | 6N | Odd number of paths |
| [General directed graph](REACH.md) | 4N² for N a power of two | Some path exists |

For instance, on 16 vertices four doublings cost 64⁴ edge visits in
this construction, compared with 1,024⁴ in the general reachability
construction. This is a factor of 65,536 in the number of visits.
The exponent still grows with the number of doublings.

## Random access and replay

[The address proof](../../../Rule30/ComplexityRouteAddress.lean)
locates any one input without building the list of commands. A digit
in radix 4N chooses both a midpoint and a call. Read the digits in
order and keep just the two endpoints, a layer index and one of
six modes. A final digit selects the command in the ten-command
edge test. All commands are installed before evolution.

```sh
make orbit_fast
python3 -m research.general.complexity.route
python3 -m research.general.complexity.route --three
python3 -m unittest tests.python.general.test_complexity_route
lake build Rule30.ComplexityRouteFunctional
```

On two vertices, the raw cell at site −227,309 at tick 549,192
distinguishes the edge 0 → 1 from the self-loop 0 → 0. The
three-vertex example runs two doublings. In the AVX-512 replay,
site −4,043,469 at tick 9,769,992 was high on 0 → 1 → 2 and low
on 0 → 1 → 0, with the same target 2 in both runs.
The [tests](../../../tests/python/general/test_complexity_route.py)
also check the permutation library on every entering state, all
two-vertex partial functions, and larger layered products.

## A stationary alarm

In the standard experiment a final fixed zero makes the register
end at label 2 exactly when the answer is yes. Remove that instruction.
The identity permutation on a negative instance now leaves label 2
unchanged. A positive instance moves it away from 2. The same trick
works for the [odd-path test](PARITY.md).

The [alarm wiring](../../../Rule30/ComplexityAlarm.lean) prepares
one initial row from constants and unaltered edge bits between a
checkerboard on the left and zeros on the right. The [graph
theorems](../../../Rule30/ComplexityAlarmGraph.lean) say that
`010100011111001` appears at sites 0 through 14 at some time
if and only if the answer is yes. Even paths cancel for the parity
test. A directed cycle missing the target stays silent in the
deterministic test. These are statements about the entire future.

Try [both cases](graph_alarm.py) on a two-layer graph.

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.complexity.graph_alarm
python3 -m unittest tests.python.general.test_complexity_graph_alarm
lake build Rule30.ComplexityAlarmGraph
```

The replay checks the first match through a cutoff determined by
command count. On rejection Lean proves site zero is permanently
high from then on. This gives a fixed detector for these finite
programs. Their quasipolynomial cost and dependence on a finite
initial program remain.

Measured first matches in an AVX-512 replay, checking all 15 sites
on every tick from zero through the indicated cutoff.

| Program | Input | First match | Cutoff |
| --- | --- | ---: | ---: |
| Route to vertex 1 | 0 → 0 | none | 1,585,534 |
| Route to vertex 1 | 0 → 1 | 1,585,486 | 1,585,534 |
| Layered parity | One path | 2,344,846 | 2,344,894 |
| Layered parity | Two paths | none | 2,344,894 |
