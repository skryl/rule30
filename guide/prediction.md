# Predicting a cell and simulating other rules

[Project overview](../README.md) · [Reading guide](README.md) · [Research priorities](../research/project/handoff/december25.md)

How much computation can a finite row do? The first two sections give constructions. The last section asks whether one can transfer a universal rule to Rule 30 by grouping cells.

## Circuits and prediction

**[Any NC¹ computation](../research/general/complexity/POSITIVE.md)** fits
in a polynomial-length row. This covers circuits of logarithmic depth
with bounded fan-in and shared gates. Each cell starts as a constant
or a copy of an input bit. After a fixed number of ticks, one
ordinary cell gives the answer. The [Lean proof](../Rule30/ComplexityUnsigned.lean)
checks the input restriction, output and polynomial cost. This gives
a lower bound for predicting Rule 30 from arbitrary initial rows.

[How much work does the encoder do?](../research/general/complexity/UNIFORM.md)
For uniform NC¹, a cell address and the input length suffice to name
its source in logarithmic time. The [address proof](../Rule30/ComplexityUniformAccess.lean)
follows just one path and uses no input values. A binary command word
also gives a fixed NC¹-complete language inside ordinary prediction.

**[A fixed alarm for NC¹](../Rule30/BobbinLogicTailPrimeRotorAcceptance.lean)**
works without a timer. Watch sites 0 through 14 for `010100011111001`.
A true circuit produces this pattern. On a false circuit, a checkerboard
advances up to site zero and locks it high before the late signal
can arrive. Lean proves silence at **every tick**. See the
[construction and replay](../research/bobbin/logic_return/Prime.md).
A separate [first-arrival version](../Rule30/BobbinLogicTailPrimeRotorBarrington.lean)
reports both answers. The computation still has finite length set at
launch. An unbounded program that can drive the alarm remains open.

A [five-state instruction](../research/general/complexity/MERGE.md)
can now choose between any two transition tables, including merges
and resets. Each bit that varies in the initial row is an unchanged
copy of one input. All 9,765,625 pairs are covered by the same proof.

**[Can the number of states grow?](../research/general/complexity/SWEEP.md)**
A [thirty-state machine](../research/general/complexity/THIRTY.md) uses
59 distinct pulse counts. Every vertex can ask its own input question.
A physical zero test drives the next operation. The [Lean theorem](../Rule30/ComplexityThirty.lean)
covers any finite number of layers. A [clock spacer](../research/general/complexity/SHIELD.md)
keeps input bits independent at exponential cost. We still need a
polynomial-cost construction as the number of states grows.

[Directed reachability](../research/general/complexity/REACH.md) takes
another route. For a graph of any size, each starting cell copies one
edge bit or a constant. One cell answers whether a path exists between
two vertices. The cost is quasipolynomial in the vertex count, so
NL-hardness for explicit rows remains open. Two refinements reduce
the number of calls per possible midpoint. [Path parity](../research/general/complexity/PARITY.md)
uses six to determine whether a layered graph has an odd number
of paths. [Deterministic reachability](../research/general/complexity/ROUTE.md)
uses four when each vertex has at most one outgoing edge.

[Shared parity tests](../research/general/complexity/MIX.md) now handle
arbitrary branching. They cut the leading term of log₂ time in half
at large sizes. Every graph with the same size and endpoints uses
the same masks. Choosing those masks is nonuniform and executing
the program is still quasipolynomial.

With [binary address tables](../research/general/complexity/BINARY.md)
a small description can specify every cell of an exponentially long
row. Predicting one bit on this template is P-complete reading addresses
high bit first and PSPACE-complete reading low bit first. Both use one
Rule 30 orbit. [Ordinary prediction](../research/general/complexity/README.md)
on explicit binary rows still has a gap between NC¹-hardness and P.

## Compact rows

A repetition tree joins literal strings and repeats them by counts
written in binary. A short tree can print an exponentially long input.
[Looking up one bit](../research/general/complexity/SUCCINCT_GATE.md)
at a binary index is P-complete even at tick zero. The lookup itself
can account for the difficulty.

Two trees can describe disjoint sets of high cells. Combine them once
and run Rule 30. In the prescribed layout a five-state computation
uses one stream as data and the other to enable commands. A timed
read and a [first report](../research/general/complexity/SUCCINCT_FIRST.md)
at sixteen fixed sites are each PSPACE-complete under polynomial-time
reductions. In the second problem the observer supplies no clock.
The answer concerns a finite formula. Later reports are unrestricted.

If [one tree already prints the merged timed layout](../research/general/complexity/SUCCINCT_SINGLE.md),
the prescribed question is in deterministic logspace. The two-tree
compiler can require exponentially many bits to merge exactly. For
arbitrary rows with a supplied binary site and time, one tree gives
a P-hard lower bound and two give a PSPACE-hard lower bound.
Both problems are in EXPTIME. The tight bounds remain open.
[Book pages 329–331](https://rule30.computer/rule30-computer.pdf#page=329)
illustrate these differences.

## Can Rule 30 compute every Boolean function?

**Yes, with copies of inputs.** The [variable-width lookup](../research/general/lookup/SELECTOR.md)
stores a table of 2^k bits and an address of k bits. Each table bit
occupies one physical cell. The address has one copy per entry. All
remaining cells are constants. The result appears at a single site
after (396k + 660) × 2^k + 85 ticks. A [stationary version](../Rule30/SelectorAlarm.lean)
reports a high entry exactly once at a fixed 193-cell detector.

For every k, a [single finite seed](../Rule30/SelectorAtlas.lean)
displays all k-input Boolean functions on one output row, one per
region. The construction also [works on a ring](../Rule30/SelectorCycle.lean).
This is unrestricted functional completeness in the terminology of
[Castronuovo, Dennunzio and Margara](https://arxiv.org/abs/2610.34096).
Whether one copy of each address bit suffices in every arity remains
open. A [sufficient condition](../research/general/lookup/SINGLE_COPY.md)
is to find, for each width, one surrounding pattern that restores
arbitrary input bits and flips an extra low bit. The lookup with
copies has a predetermined runtime.

A [second compiler](../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverBoolean.lean)
turns a Boolean formula into a sequence of five-state switches. Each
switch has a [separate cell](../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverBoard.lean)
in the initial row. A switch can use the same input bit as another
switch. The output is a single Rule 30 cell. The padding between
switches can grow extremely quickly.

How fast could a lookup be? If each initial cell depends on at most
one table or address bit, [any single-cell lookup](../Rule30/SelectorBounds.lean)
with k ≥ 1 needs at least (2^k + k) / 2 ticks. This bound treats the
table itself as input. For general Boolean cellular automata, two
[small examples](../research/general/lookup/CDM_SPLIT.md) show how
repeating inputs or switching to a ring can change which functions
a seed can display.

## Can we turn Rule 30 into Rule 110 by grouping cells?

**No single labelling of disjoint blocks works on every row.**
For Rule 30 and [fifteen other rules](../Rule30/CoarseSixteen.lean),
any such labelling whose future is determined by the current labels
must either retain every bit of information or give every block the
same label. The conclusion holds for any positive number of ticks
and any fixed shift of the block boundaries. A simulation that uses
only specially prepared rows remains possible.

The [complete classification](../research/general/block_codes/SIXTEEN.md)
covers all 256 elementary rules. For each of the other 240, some block
of width m between two and nine admits a nonconstant binary label
that follows an elementary rule every m ticks. This includes labels
that always become zero after one update. [See the Lean proof.](../Rule30/CoarseClassification.lean)
[Cappallo’s earlier proof](https://github.com/WolframInstitute/Rule30PrizeKit/pull/614)
covers Rule 30 at every width. His [six-symbol example](https://github.com/WolframInstitute/Rule30PrizeKit/pull/616)
shows that a restricted alphabet can carry a shift.

**Can we just restrict which rows are legal?** Try one blank and
one nonblank word of the same length, with at least two cells per word.
From a single high cell, [the shortest possible word](../research/general/block_codes/BLANK_WIDTH.md)
at every positive tick t has exactly 2t+1 bits. The entire occupied
row must fit in one tile. For any seed with a leftmost high, all
bounded widths eventually fail, even if the word and alignment
change each time. Local windows, nonblank western backgrounds and
larger alphabets remain open.

Allowing [arbitrary gaps between disjoint copies](../research/general/block_codes/COPIES.md)
admits exactly two shorter descriptions from a single high. At ticks
3 and 7 the whole row splits into copies of `11`. For t ≥ 17, the [exact test](../Rule30/BlankCodeExactSpan.lean)
for whether any seed of span B can still give multiple copies is
2t ≤ B, with two extra ticks if B has remainder 2 modulo 3. A
32-cell seed can reach tick 18. No 33-cell seed can reach tick 17.
Only [two seed families](../Rule30/BlankCodeTerminal.lean) reach any
tick t ≥ 17 with 2t > B.
