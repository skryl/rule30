# PSPACE-complete prediction on the original five-rule source

**A fixed binary question about one run of five-rule Bobbin is
PSPACE-complete under logspace many-one reductions.** The input consists
of a concatenation grammar for the initial queue and a unary number of
sweeps. The answer is the third bit from the rear of the queue at that
sweep, with a missing bit counted as false.

This is a result about the [cyclic tag source](../../../Rule30/ForwardLoomBobbin.lean).
The grammar can describe an exponentially long queue. With an
explicit initial queue, a [separate construction](Processor.md)
gives P-completeness for unary command-time prediction. The positive
NC¹ projections below use a logarithmic number of sweeps.
PSPACE-hardness on explicit queues, transfer to ordinary Rule 30, and
unbounded Turing universality remain open for this argument. In particular,
the number of individual commands in a sweep is data-dependent.

## Exact problem

* A straight-line program (SLP) is a topologically ordered list of
  definitions. Each is empty, a literal 0 or 1, or the concatenation of
  two earlier definitions. A designated root specifies the queue.
  There is no arithmetic, random access, or repetition instruction.
* Start at command 0. Each command removes the front symbol. A high
  appends the corresponding word from
  `10000, 00100, 01000, 0, 00110`. A low appends nothing. Advance the
  command modulo five in either case.
* A sweep executes exactly as many commands as the queue length at
  its start. An empty queue remains empty. Sweep 0 denotes the initial
  configuration. The question at unary sweep t is whether the symbol
  at reverse index 2 is high.

The Lean theorem
[`Query.result`](../../../Rule30/BobbinLogicReturnComplexityBinary.lean)
proves the following reduction at the binary source level. For a closed
prenex quantified Boolean formula with n quantifiers and matrix e, choose
any d at least its conjunction depth after writing it with conjunction,
negation and constants. One initial word suffices. At sweep
**7n + d + 2** the bit exists and equals the formula's truth value.
The two possible terminal five-bit words are exactly `10000` and `00100`.
Neither branches nor commands are supplied during the orbit.

## Why this works

### The shift at a history is a Boolean register

Keep the ordered positions of high symbols modulo five and the absolute
write cursor modulo five. This [exact sweep description](../../../Rule30/ForwardLoomBobbinFifo.lean)
consumes a word of high residues. At entering cursor p the emissions are

| high residue | emitted residues | next cursor |
| --- | --- | --- |
| 0 | p | p |
| 1 | p+2 | p |
| 2 | p+1 | p |
| 3 | empty | p+1 |
| 4 | p+2, p+3 | p |

All residues are modulo five. Give a word W a list of entering cursors,
one per sweep. Scan W at the first cursor, its emitted word at the
second, and so on. The list of exit cursors is its action on the
history. Concatenation U V acts by U first and V second.

Each output coordinate equals its input plus a function of earlier
coordinates. In particular the action on histories of length h has
order dividing 5^h by [Action.order](../../../Rule30/ForwardLoomBobbinAction.lean).
Write W⁻¹ for 5^h−1 copies of W when reasoning at that length.
This is a positive word of the original source.

At history x, W represents a bit a when it carries x p to x (p+a)
for every phase p. Deeper actions can be arbitrary. Negation uses
W⁻¹ followed by a word carrying the constant one.

### A double commutator computes AND

Write [A,B] for A B A⁻¹ B⁻¹. Suppose A and B carry bits a and b at
x. Supply V whose action at x keeps r unchanged and adds
β(r) = [r=2] to the following cursor. At x r the inner commutator
[B,V] adds β(r+b)−β(r) to the next coordinate. The otherwise unknown
effect of B on that coordinate cancels when B⁻¹ is applied.

The outer commutator [A,[B,V]] at x 0 adds

    β(a+b) − β(a) − β(b) + β(0) = a AND b.

It leaves x 0 fixed. Set h to |x|+2 for both commutators. This gives
one extra history coordinate per conjunction, independently of how its
arguments were implemented. See [diff and gate_ok](../../../Rule30/BobbinLogicReturnComplexity.lean).
The lamp V at the empty address is `303333`, whose first scan at r
leaves r unchanged and emits r+1. The next cursor advances exactly
when r+1=3.

### All assignments share a single word

Encode false and true in six-phase packets `001111` and `111111`.
For each digit j there are [fixed words](../../../Rule30/BobbinLogicReturnCallsBus.lean)
P₀(j), P₁(j). On entering packet b each keeps the packet unchanged.
P_b(j) emits j after the six sweeps and P_(1−b)(j) emits nothing.
The letterwise substitution M(j)=P₀(j)P₁(j) therefore carries an
arbitrary word through either packet unchanged. Similarly the
substitution L(j)=3^j 0 3^(5−j) carries it through a single phase 0.

For an n-bit assignment the history is its packet concatenation
followed by i extra zeros. At this history, M^n L^i applied to digit
3 carries one. The same substitutions applied to the lamp give V.
The word

    M^j P₁ M^(n−1−j) L^i (3)

carries variable j. Here substitutions compose from right to left
and indexing starts at zero. The formula compiler assigns a node its
requested i and both children of a conjunction i−1. It uses the
same i through negation. The leaf and matrix proofs are in
[Route](../../../Rule30/BobbinLogicReturnComplexityRoute.lean) and
[Formula](../../../Rule30/BobbinLogicReturnComplexityFormula.lean).

Order variables from innermost to outermost quantifier. Having eliminated
k of them, the first k packets are fixed to false. The two-digit word
`31` sends the false packet to the true one and leaves no descendants.
Thus S=M^k(31) changes just the next packet on the histories of interest.
If W carries the current truth function, then on next-packet false
the words W and S W S⁻¹ respectively carry both possible evaluations.
Their conjunction implements a universal quantifier. Negate, conjoin
and negate again for an existential one. This costs one new zero
coordinate in either case. The [inductive proof](../../../Rule30/BobbinLogicReturnComplexityQuantifier.lean)
uses the same W twice, a crucial sharing opportunity.

### Close the run without external phase control

The 17-digit word C=`31011103120003343` changes six zeros into the
false packet and disappears. The prefix C M(C) … M^(n−1)(C) prepares
the n false packets. Conjugate the finished word by this prefix.
Its action on h+1 zeros now gives h zeros followed by the answer b,
where h=7n+d. Append one last digit 0. That marker sees h zeros
followed by b, so its final residue is b. Its own exit phases are
unchanged. [Scale.closes](../../../Rule30/ForwardLoomBobbinScaleFlow.lean)
therefore makes these exactly the phases of an ordinary source orbit
starting with write cursor zero. Encode each initial digit j as a
five-bit block with its sole high at index j. After h+1 sweeps the last
high has residue b. One more sweep writes the terminal five-bit word
given above. The marker lies to the right of the computation, so it
sees the answer during the sweep that generates it.

## Complexity accounting

### Lower bound

Use the standard PSPACE-complete true quantified Boolean formula
problem. A polynomial-sized prenex formula over AND, NOT and constants
is enough. OR uses De Morgan's law. For clarity about uniformity, the
usual polynomial-space reachability reduction can quantify a midpoint
at each recursion level and universally select one of the two halves
for a *single* recursive test. Its endpoint variables and quantifier
layers are indexed by polynomially bounded counters, giving the
logspace version. See [Stockmeyer and Meyer, STOC 1973](https://doi.org/10.1145/800125.804029)
for the classical hardness result.

Let m be matrix size, choose d=m, and put H=7n+d+2. The initial word
above has a binary SLP of size O((m+n+1)H).

* A chain of k substitutions of the fixed types M, L and P₁ costs
  O(k+1) concatenations on a fixed final operand. Start with the five
  one-hot binary blocks. Process the substitution list **outermost
  first**. Maintain the five images by writing each new digit image
  as the concatenation prescribed by the next fixed substitution,
  referencing only the preceding layer. Each layer has constant cost.
  This also builds the prefix preparing false packets in O(n+1).
* To construct an inverse, begin with the empty word and h times
  replace the current node R by five references to R and four to W.
  The resulting exponent is 5^h−1. Each round uses at most eight binary
  concatenations, so the inverse takes O(H) nodes, without computing
  the exponentially large exponent.
* A commutator costs two such inverse blocks and three concatenations
  in addition to its previously built operands. Negation, conjunction
  and each quantifier use only a fixed number of these operations
  and new substitution chains. Repeated references to the same W
  point to its original node. Encoding a pair of node numbers takes
  logarithmically many bits.

A logspace transducer can emit this SLP. Give each syntax position in
postorder and each quantifier a block of a fixed constant times H node
numbers, padding unused entries with the empty word. Reserve the final
node in each block for its output. In postfix notation, scanning
backwards with a counter of pending operands locates a subtree's start
and child roots. The conjunction depth above any node is obtained
by rescanning the enclosing subtrees and counting conjunctions.
All offsets, remaining depths, layer indices, variable numbers and
node references fit in O(log(m+n+2)) bits. Generate each template
with these counters and the fixed words above. No truth evaluation,
exponent expansion or storage of previously emitted blocks is needed.
The unary horizon is linear. This proves PSPACE-hardness even on
queues that are concatenations of five-bit one-hot blocks.

### Upper bound

For an arbitrary input SLP of g nodes the initial word has at most 2^g
bits. One sweep increases the length by at most a factor of five.
To stream sweep k, use a depth-first traversal of the initial SLP
feeding k consecutive one-sweep transducers. Each transducer consumes
one bit, advances its phase, and forwards at most five bits. Only the
unfinished suffix of one appendant per layer must be stored. The input
traversal needs O(g log(g+2)) bits and the transducers O(k) bits.
Keep the last three output bits.

The starting phase at layer zero is zero. After streaming the first
k layers, the final phase of layer k−1 gives the starting phase of
layer k. Repeat for k=1 through t, retaining the list of starting
phases and restarting the input traversal each time. Empty sweeps
are handled by the same procedure. This proves membership in PSPACE
for unary t. The executable function `stream` implements this
algorithm, which can take exponential time.

The Lean [grammar](../../../Rule30/BobbinLogicReturnComplexityGrammar.lean),
[template costs](../../../Rule30/BobbinLogicReturnComplexityCost.lean)
and [reduction theorem](../../../Rule30/BobbinLogicReturnComplexityBound.lean)
give a joint bound for the very same binary queue and query. With d=m,
`Grammar.reduction` starts from three nodes (empty, low and high) and
uses at most **12,000(m+n+1)²** concatenations. Each concatenation
references two prior nodes. The membership algorithm, logspace
uniformity argument and the connection to standard TQBF hardness above
are mathematical proofs outside Lean.
Group commutators and compressed word problems have substantial prior
literature, including [Bartholdi, Figelius, Lohrey and Weiß](https://doi.org/10.1145/3569708).
The decision problem here asks about a specified binary bit in one
fixed cyclic tag process.

## Explicit queues and NC¹

There is also a grammar-free result.
[`Rows.explicit`](../../../Rule30/BobbinLogicReturnComplexityWidth.lean)
proves that every NAND formula of depth d has a list of at most
**5(60^(d+1)+1)** binary input positions. Each position is a constant
or a single uncomplemented input variable. One layout serves all
assignments. The third symbol from the rear after exactly d+2 sweeps
is the formula value.

Why does the explicit size stay manageable at logarithmic depth?
A naive expansion of all the nested inverses would pay a factor
exponential in d at every level. Instead [keep both orientations](../../../Rule30/BobbinLogicReturnComplexityRows.lean)
of each subformula. The inverse of an action U V uses the inverse
of V followed by the inverse of U. Apply the 5^(d+1)−1 repetition
only to the primitive words. A variable controls all the one-hot
slots in its primitive, changing a disabled slot to five lows.
Each five-bit block has the same width for every assignment.

The [NAND compiler](../../../Rule30/BobbinLogicReturnComplexityNand.lean)
has an exact recurrence. Put H=d+1. For a leaf at level i the total
number of slots in the forward and reverse lists is 5^H·6^i. Given
children of total widths A and B at level i, the next pair has width
2A+4B+5·5^H·6^(i+1). This is at most 5^H·12^(i+2) by induction.
Use only the forward list, append a single fixed marker and multiply
by five to count literal bits.

Unrolling a bounded-fan-in circuit of depth O(log n) gives a NAND
formula of depth O(log n) with at most polynomially many leaves.
The displayed bound is polynomial in n, and hence the explicit
prediction problem is NC¹-hard under **nonuniform positive
projections**, including when both the horizon and all but the
copied input positions are constants of the family. The P-hardness result uses the separate
[packet construction](Processor.md), with a linear number of
sweeps in the circuit size.

## Replay

From the repository root, run

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_complexity E 0 --run
python -m research.bobbin.logic_return.bobbin_logic_return_complexity A 0 --run
python -m research.bobbin.logic_return.bobbin_logic_return_complexity EA '(0,1)'
python -m research.bobbin.logic_return.bobbin_logic_return_complexity_rows '((0,1),(2,True))' --input 110
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_logic_return_complexity*.py'
lake build Rule30.BobbinLogicReturnComplexityBound Rule30.BobbinLogicReturnComplexityWidth
```

The first two examples yield true and false after nine sweeps.
The existential example uses 674 DAG nodes for an initial
3,638,714,698,969,967,040,970,705,395 bits. The Python builder interns
common nodes for convenience. Its exact `--run` replay applies the five
binary appendants to shared words at every sweep. This faster method
can use exponential memory. Use it only on tiny examples. The third
example builds a two-quantifier grammar without replay.

The fourth example is a literal 112,685-bit queue computing
`(x AND y) OR z`. On input 110 it executes 166,271 commands in four
sweeps and ends in `00100`. All eight inputs are checked by raw
source replay in the tests.
