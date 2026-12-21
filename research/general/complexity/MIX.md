# Directed reachability by shared parity tests

Fix N vertices, a start x and a target z. An input is an arbitrary
N by N array of edge bits. The program answers whether **any directed
path from x to z exists**, including a length-zero path. An ordinary
Rule 30 row is prepared once. Every cell starts as a constant or a
copy of one edge bit. There is no external graph traversal at run time.

The [one-pass theorem](../../../Rule30/ComplexityMixCollect.lean)
reduces the leading term in the base-two logarithm of the physical
time from 2d² to d² for N = 2^d. This is an asymptotic improvement.
The bound remains quasipolynomial, and the choice of tests is
**nonuniform**. It does not establish NL-hardness of prediction by
polynomial-size projections. The [earlier compiler](REACH.md) has
an efficient address algorithm and is faster on small graphs.

## Why try parity?

Counting paths modulo two has a cheap addition operation in the
[five-state machine](PARITY.md). Two equal register swaps cancel.
The problem is that exactly two paths to the same target would give
silence. We can change which paths contribute using masks chosen
before seeing the edge bits.

In the [worked implementation](mix.py) consider these five edges.

~~~text
0 ───────────────────→ 3
│                      ↑
├──────────→ 2 ────────┘
│            ↑
└────→ 1 ────┘
~~~

Reachability is true. The three output bits of the first trial are
all zero. The second trial gives 010. The two trials together work
on **all 65,536 four-vertex adjacency matrices** with endpoints 0 and 3.
That check evaluates the small matrices. The Rule 30 theorem covers
the expanded row. A direct orbit replay is practical at two vertices.

## How a trial works

Let d be the ceiling of log₂ N and let b = d + 1. Use H = 2^d
layers so a shortest path always fits. Every vertex has a self-loop
for padding shorter paths. Make b copies of each vertex, called lanes.
Light only lane 0 of the start at time zero.

For one layer, use b masks of Nb bits each. Write m[r,i] for mask r
at incoming lane i. Lane r of vertex y receives the XOR of all
currently lit lanes i satisfying both conditions below.

1. The edge from the vertex of i to y exists, or that vertex is y.
2. The fixed mask m[r,i] is one.

Each expanded edge therefore needs just a zero, a one or the
original adjacency bit. For every mask, a lit lane at z certifies
a path. This follows by walking backwards through one nonzero
summand at a time. Only missed paths need to be controlled.

## Choosing masks that cover every graph

For the existence proof, take a list of reachable graphs. Choose
one witness path per graph. Witnesses are used only to prove there
is a single layout that handles the whole list. The final input
wires never ask which witness belongs to a graph.

* **One mask.** Given any list of nonzero bit vectors, a common mask
  has odd overlap with at least half. Group each vector by its
  lowest set bit. Process groups from high to low. Changing the
  corresponding mask bit toggles the entire group and leaves all
  earlier groups alone. Pick the better of the two settings.
  [Lean proof](../../../Rule30/ComplexityMixSelect.lean)
* **One layer.** Repeat on the missed vectors b times. At most a
  fraction 1/2^b are still missed. Each surviving graph has a lit
  lane on its witness path. Its next vertex therefore has a nonzero
  incoming vector before masking.
  [Repetition](../../../Rule30/ComplexityMixRepeat.lean) and
  [layer update](../../../Rule30/ComplexityMixLayer.lean)
* **One trial.** Over H layers at most H/2^b = 1/2 of the original
  list is lost. The argument ignores paths that reappear later.
  [Lean proof](../../../Rule30/ComplexityMixTrial.lean)
* **All graphs.** There are at most 2^(N²) graphs. Repeat on the
  remaining graphs N²+1 times and fewer than one failure remains.
  Every graph uses the same masks and the same order of trials.
  [Coverage and absence of false positives](../../../Rule30/ComplexityMixCover.lean)

The masks occupy at most (N²+1)HNb² bits, polynomial in N.
The demonstration finds them by enumerating graphs, so generating
this advice is expensive. Self-loops are already forced and need
no separate choices. The implementation ends synthesis when all
positive inputs have been covered.

## Two Rule 30 readouts

[Matrix composition](../../../Rule30/ComplexityMixProduct.lean)
identifies the forward lane calculation with the low bit of the
number of expanded paths. The path program uses 10(6Nb)^d binary
commands per final lane. Two physical designs combine the results.

* The [balanced tree](../../../Rule30/ComplexityMixTree.lean)
  combines all the bits by disjunction. The
  [compiler](../../../Rule30/ComplexityMixCompiler.lean) provides
  two installations. One gives the central bit at a fixed time.
  The other presents the same 15-site [stationary alarm](ROUTE.md#a-stationary-alarm)
  as the deterministic graph program. It stays silent forever
  exactly when the target is unreachable.
* The [one-pass collector](../../../Rule30/ComplexityMixMerge.lean)
  uses irreversible [merge fields](MERGE.md) to retain a success.
  It supports both a raw timed bit and a
  [fixed all-time alarm](../../../Rule30/ComplexityMixAlarm.lean).

The collector starts at label 2. Each lane test either does nothing
or exchanges 0 with 4 and 1 with 2, leaving 3 unchanged. Three L
fields with inputs 0, 1, 1 then map 1 and 3 to 3 and preserve 2.

| Register before a test | Lane bit | After test | After three fields |
| --- | ---: | ---: | ---: |
| 2, pending | 0 | 2 | 2 |
| 2, pending | 1 | 1 | 3 |
| 3, found | 0 | 3 | 3 |
| 3, found | 1 | 3 | 3 |

One final L field with input 1 sends 3 to 2 and 2 to 0. The raw
answer cell is high exactly at label 2. Every lane test runs once.

For a stationary alarm, omit the final conversion. Label 3 now
rings early. The late signal from label 2 is blocked forever.
The [receiver](MERGE.md#stationary-acceptance) works directly on
the mixed fields. Its timing includes preparing the final report
and differs from the raw cell time in the table below.

## Exact costs and checks

With the full (N²+1)b lane tests, the one-pass orbit takes

~~~text
T = 5208 + (67800 (6Nb)^d + 15588) (N²+1)b
~~~

Use the 2T+1 bits in the backward light cone. For N = 2^d, this
gives log₂ T = d² + d log₂(d+1) + O(d). The earlier construction
has log₂ T = 2d² + 2d + O(1). The table compares formulas for an
explicit row of each size, with no mask synthesis time included.

| N | Earlier log₂ ticks | One-pass log₂ ticks |
| ---: | ---: | ---: |
| 16 | 56.90 | 62.00 |
| 64 | 100.90 | 99.21 |
| 256 | 160.90 | 145.26 |
| 1,024 | 236.90 | 199.95 |

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research.general.complexity.mix --vertices 4
python3 -m research.general.complexity.mix --cost 256
python3 -m research.general.complexity.mix --replay
python3 -m unittest tests.python.general.test_complexity_mix
python3 -m research.general.complexity.merge_alarm --graph --size
# Optional long physical replay of both inputs
python3 -m research.general.complexity.merge_alarm --graph
lake build Rule30.ComplexityMixAlarm
~~~

In the two-vertex example one trial and two lane tests suffice.
On the AVX-512 runner, site −1,361,981 at tick 3,290,784 was low
for the single edge 0 → 0 and high for 0 → 1. The
[replay](mix.py) also checks the intermediate five-state markers
against the commanded transitions on those runs.

The [stationary version](merge_alarm.py) uses the same two input graphs
with the final output conversion omitted. The AVX-512 replay checked
the word `010100011111001` at sites 0 through 14 from tick zero.
Both inputs used one layout with 24 pin copies and cutoff 9,265,822.

| Single edge | First match |
| --- | --- |
| 0 → 0 | None through tick 9,265,822 |
| 0 → 1 | Tick 9,265,774, exactly 48 ticks before cutoff |

The full check took about 43 minutes including preparation of the
guard. Use `--size` to skip the guard and both trajectories. The replay
tests this finite example. The [Lean proof](../../../Rule30/ComplexityMixAlarm.lean)
establishes the all-time event equivalence for the compiled family.
