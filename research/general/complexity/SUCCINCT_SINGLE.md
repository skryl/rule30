# What a single repetition tree can express

Consider the [timed prediction template](SUCCINCT_GATE.md) with
**one** compact word already printing the combined physical row.
There are two separate issues.

* Exact merging can cost exponentially many bits. This holds even
  for two periodic streams, and for the specific NOR table compiler.
* Predicting the prescribed output of a valid single-tree template
  is in deterministic logspace. The same bound includes validation.
  A freely specified binary site or time changes the question.

The first statement concerns the actual initial configuration. The
second allows a different initial configuration with the same answer.

## A bound on distinct windows

A word with L bits of [code](../../../Rule30/SuccinctCode.lean) has at
most kL distinct contiguous windows of k bits for every positive k.
The [window proof](../../../Rule30/SuccinctComplexWindows.lean) gives
representative starting positions by induction on the syntax.
A literal contributes at most its length. A join inherits the two
sets of positions, shifted as needed, plus at most k starts crossing
the join. In a repetition, reduce the start modulo the block width.
Either the window fits within one block, or the reduced start lies
within k cells of the first boundary. This argument also works when
the window spans many short copies. An empty repetition has no
nonempty windows.

The [physical pin proof](../../../Rule30/SuccinctComplexPhases.lean)
lets us recover both logical streams in any window of whole records.
The data and enable bits of record j are at sites
−6591−9586(10j+s) for s = 4 and 5 respectively. The window has
95,860 bits per record. Reversing every window to read it from east
to west preserves distinctness.

## Two periodic streams

Take p = 2^m, q = p+1 and R = 3pq. Among R records, make every p-th
data bit and every q-th enable bit high starting at index zero.
Each stream is just repetitions of one high followed by zeros.
The two **physical** codes together use at most
287,580(60+8m)+19,360 bits, including controllers, header and footer.

The first pq windows of 2q whole records are all distinct. Equality
of the windows starting at i and j would imply p and q both divide
j−i. For instance at offset p−(i mod p) the first data stream has
a high, so the second must also have one there. The same test works
for q. Consecutive positive integers are coprime. Thus a single
word printing their exact OR needs pq ≤ 191,720qL, or
**L ≥ 2^m / 191,720**. The full inequality and the two code costs
are checked by [`Windows.separation`](../../../Rule30/SuccinctComplexSeparation.lean).

## The actual compiler has the same obstruction

The stronger bound uses the [table definition](../../../Rule30/SuccinctComplexAddress.lean)
and the [periodic selector](../../../Rule30/SuccinctComplexPulse.lean).
For every m-input NOR table, put n = 2^m, C = 2·16^g and P = 4^m C.
The raw data and enable sheets use (n+1)P records. A single word
printing the exact combined patch needs **L ≥ (n−1) / 191,720**.
[The theorem `Windows.compiler`](../../../Rule30/SuccinctComplexIncompressible.lean)
holds regardless of the circuit output.

The [data stream](../../../Rule30/SuccinctComplexBlocks.lean) consists
of n blocks of P records, separated and followed by zero padding. Each block is 4^m copies
of the same C-bit gate word. Its first bit is high by induction
from the terminal `10`. Block j begins at jP+D_j where

~~~text
D_0 = 0
D_(j+1) ≥ D_j + C
D_(n−1) ≤ P − C
~~~

Indeed the bottom node has one block at displacement zero.
With r inputs already included, the displacements are at most
(4^r−1)C. Adding the next input concatenates two copies of that
list of displacements, adding 4^r C + W to the second list.
This follows by subtracting 2^r P from the pivot. The wire weight
satisfies 0 ≤ W < C, so the gap between lists is at least C and the
new maximum is at most (4^(r+1)−1)C. All remaining cells are padding.

A [high data bit](../../../Rule30/SuccinctComplexMarkers.lean) preceded by C
consecutive zero data bits marks a block start. No other high qualifies, since every C-th bit inside
the block, starting at its first bit, is high. Now take the windows
of 2P whole records starting at iP+h for 0 ≤ i < n−1 and 0 ≤ h < P.

1. The first P records contain exactly one enable pulse. Its offset
   determines h modulo P, since the pulse train has fixed phase X.
2. The window includes the entire interval from (i+1)P through
   (i+2)P−1. Its unique marked data start is at displacement D_(i+1).
   All C preceding bits needed to recognize that mark are in the
   interval because D_(i+1) ≥ C. The displacement determines i.

Thus the windows are distinct and (n−1)P ≤ 191,720PL. This applies
in particular to the compiled quantified formulas. The same bound
follows on paper for the [first-report patch](SUCCINCT_FIRST.md) with its opposite
orientation, since the windows lie wholly inside the records.
The argument concerns the exact spelling of the merged row. It
leaves open other ways of encoding the computation.

## A logspace upper bound for a single timed tree

In the timed template, the site and tick follow from the record
count. The expanded row is a regular-language input for this one
question. Scan east to west. Check the fixed header, ten-field
records and the final zero field. Check the controller cells and
the required equality among repeated pins within each record.
Starting at label 2, apply the five-state transition on every field,
including the final zero, and accept at label 2. All group lengths
and buffers are constant. Reversal preserves regularity, so the
increasing-site order used by the word works too.

For any fixed automaton with N states, store the entire state map
of each subtree. Compose at joins. At a repetition of count t, use
the t-th power with t unchanged below N, and otherwise replace t by
N + ((t−N) mod N!). After N steps every orbit is on a cycle of
length at most N, dividing N!. The [finite-state proof](../../../Rule30/SuccinctComplexSummary.lean)
checks this reduction and its equality with the fold on the expansion.
The factorial is a theoretical constant. Actual code can follow each
orbit only until the first repeated state.

The following workspace accounting is a paper argument for the
canonical tree code of length L.

* Validate prefix syntax by scanning tags and keeping a count of
  outstanding subtrees. Check the unary digit lengths, canonical
  little-endian numbers and literal boundaries. Reject literal
  lengths exceeding L using saturated arithmetic. A copy count needs
  only a residue modulo N! and a test against N.
* Use input positions and rescans to find each subtree end, child
  sizes and parent. These positions and counters take O(log L) bits.
  Parent search can try each earlier node and test its child starts.
* At a join visit the child with larger **code length** first,
  breaking ties to the left. Keep its constant-size map on a stack
  during the visit to the smaller child. Each such child has at most
  half its parent's code length, hence at most O(log L) maps are
  pending. On return, recompute parent and orientation by rescanning.
  Unary repetitions need no stack entry. Each edge is traversed twice
  apart from the rescans.

This gives deterministic logspace even with malformed inputs rejected.
It also allows any additional fixed-period mask by carrying its phase
in the automaton. Consequently a polynomial-time reduction of the
PSPACE-complete two-sheet question to this single-tree timed question
would imply P = PSPACE. A direct logspace reduction
from quantified Boolean formulas to the single-tree question would
imply L = PSPACE, ruled out by the space hierarchy.

For an unrestricted single raw tree with supplied binary site and
time, P-hardness already holds at time zero by [bit lookup](SUCCINCT_GATE.md#why-one-bit-of-a-tree-is-p-complete).
In that reduction the word width is 2·16^g, so a transducer can
also place the requested bit relative to a fixed eastern boundary.
Explicit cone simulation gives an EXPTIME upper bound. The finite
scan gives no general bound of L for that case. The separate problem
of L-hardness for polynomial-size explicit cones remains open.

## Reproduction

~~~sh
LEAN_NUM_THREADS=1 lake build Rule30.SuccinctComplexIncompressible Rule30.SuccinctComplexSummary
~~~
