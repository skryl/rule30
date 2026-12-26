# Two repetition trees and one Rule 30 orbit

A [compact word](SUCCINCT.md) uses literal bits, concatenation and
binary repetition counts. Each occurrence has its own syntax. There
are no references to earlier subprograms. Two such words can describe
every cell of a long initial patch. Place their right ends at site 0,
combine corresponding bits by OR and leave both exteriors blank. The
two words have disjoint high cells in the construction below.

| Input and question | Classification | Reduction for hardness |
|---|---|---|
| One word and a binary index, return the bit at that index | P-complete | Logspace many-one |
| Two raw words, check the timed template below and return its central prediction | PSPACE-complete | Polynomial-time many-one |
| An explicit NOR circuit giving the selected records as a function of their binary index, use the specified compiler and read its timed result | PSPACE-complete | Polynomial-time many-one |
| Arbitrary two-word overlay, binary time and site | PSPACE-hard, in EXPTIME | Polynomial-time many-one |
| Explicit past cone of a single output | [NC¹-hard and in P](UNIFORM.md) | DLOGTIME-uniform positive projections |

The P lower bound in the first row is already in decoding. The two-word
lower bound uses an additional physical operation. The orbit takes an
ordered product of exponentially many selected inputs. The compiler
does not compute that product. The read is at a specified site and
time, with no edits to the running orbit.

## The timed template

Number cells from east to west starting with site zero. Use the
36-bit header and the two width-9,586 fields from the
[positive compiler](POSITIVE.md). Each field has one variable pin,
offset 6,555 within the field, with every other cell fixed.
With R records the two words each have width 36 + 95,860R + 9,586.

* The data word prints the header, then ten fields per record with
  command bits `0000b0000b`, then one final zero field. The bit b
  is arbitrary and can differ at every record.
* The enable word is zero except at the pins of fields 5, 6, 7 and
  8 in each record, numbered from zero. All four hold the same
  arbitrary bit s for that record.

Reject malformed codes and any deviation from these two templates.
Apply OR at matching sites and leave both exteriors blank.
Read the ordinary site −23 − 2,806(10R+1) at tick 12 + 6,780(10R+1).
Translation puts this read at the center of a usual explicit cone.

Starting from label 2, a binary zero sends labels 0 through 4 to
`12403` and a one sends them to `12430`. The ten physical fields
`0000bssssb` act as the identity for **both** values of b when s is
zero. When s is high their actions are `12403` and `32410` for b low
and high, respectively. Sequences of eight enabled records give the
four [packed operations](ADDRESSED.md) on every initial label, with
the same relabeling as the [binary table compiler](BINARY.md).

| Operation | Data on eight enabled records |
|---|---|
| I | `01001011` |
| A | `01100001` |
| B | `01000111` |
| C | `00100110` |

The [record proof](../../../Rule30/SuccinctComplexGate.lean) permits
arbitrarily many disabled records between active ones. On compiled
truth values, label 1 means true and 2 means false before the final
zero field. That field sends exactly label 1 to 2. The raw bit tests
for 2. The [sheet substitution](../../../Rule30/SuccinctComplexSheet.lean)
and [installation](../../../Rule30/SuccinctComplexInstall.lean)
identify the full physical row including all non-pin cells.

## Why one bit of a tree is P-complete

Given a word of code length L, its width plus one is at most 2^L by
[the width bound](../../../Rule30/SuccinctBalanceCheckExponent.lean).
Parse and store widths in polynomial time. To follow an index through
a concatenation, compare with the left width and subtract when going
right. For a repetition, reduce the index modulo the block width.
An out-of-range index returns zero, which also handles empty blocks.
[The lookup proof](../../../Rule30/SuccinctWord.lean) equates this with
expansion.

For hardness use the [circuit value problem](https://doi.org/10.1145/990518.990519).
Use a topologically ordered list of g NOR gates and an output index.
A read of an unavailable wire is false. This gives a constant false
input. NOR of two such inputs produces true, so the standard logspace
conversion can supply arbitrary circuit literals and implement all
Boolean gates. With no external input wires, the queried index will
depend only on g.

At any point store the number of **false** inputs to each remaining
gate, multiplied by two. Unassigned wires provisionally count as false.
If the remaining gates after the next one have capacity C, write the
current index as dC+x. Here d is 0, 2 or 4 and 0 ≤ x < C. The terminal
capacity is two, with index one for a false output and zero for true.
Each gate multiplies capacity by sixteen. Thus C = 2·16^j when j later
gates remain.

For wire i being written, W is the sum of its contributions to later
digits, counting each use separately, plus one if i is the output.
It is computed from the list of edges alone. A true NOR output
subtracts W from x. A false output leaves x unchanged. In particular
W ≤ x on the true branch. The [gate word](../../../Rule30/SuccinctComplexNor.lean)
has this structure.

~~~text
V = word for remaining gates, of width C
B = four copies of V followed by W zeros
new word = two copies of B, with trailing zeros to width 16C
~~~

The address dC+x lies in the first B for d = 0 or 2, with residue x
modulo C. For d = 4 it lies in the second B at offset x−W. The
terminal word `10` gives the requested result. With no external wires
the initial index is 1 + 8(16^g−1)/15. The theorem
[`Nor.single`](../../../Rule30/SuccinctComplexEnd.lean) checks the
address and output for every program.

Only one copy of V occurs in the **code**. Every padding length has
O(g+1) bits. A transducer can print each weight by scanning later gates
in order of increasing digit position. Each digit needs two equality
tests on wire names. Printing the other padding length uses subtraction
with one borrow, and another scan suffices to find its binary length.
Counting wires and positions takes logarithmic workspace. Prefix tags
are emitted in forward gate order and the closing padding in reverse
order. This gives a logspace reduction and O((g+1)²) code bits.

## A periodic enable word selects the whole truth table

Now allow m external input wires before the g gates. Let

~~~text
C = 2·16^g
P = 4^m C
X = C(4^m−1)/3 + 1 + 8(16^g−1)/15
R = (2^m+1)P
~~~

The [address construction](../../../Rule30/SuccinctComplexAddress.lean)
builds one data tree of width R whose bit at jP+X is the output of
the NOR program on binary input j, for 0 ≤ j < 2^m. Every other
index may hold other data. A [second tree](../../../Rule30/SuccinctComplexPulse.lean)
has one high bit at offset X in each of 2^m identical periods of
width P, then P zeros. Its entire spelling depends only on m and g.

The top input bit is consumed first. With r more bits after the one
being consumed, the next pivot is 2^r P + 4^r C + W. Pad the child
word to the pivot width, take two copies and pad to width
2^(r+1) P + 4^(r+1) C. A high input selects the second copy and
subtracts the fixed wire weight W from the pending gate digits. A
low input selects the first. The term 4^r C reserves room for the
weights. Residual multiples of C disappear in the 4^m copies of the
gate word at the bottom. Every operation is a repetition or a join
with zero padding. In particular, no query is answered in advance
during printing.

## Quantified formulas and size

Use a fully quantified formula with n variable names, q quantifiers
and a matrix of binary conjunction depth r after expressing OR by
negation and conjunction. For quantified CNF, balance the binary
trees of conjunctions and disjunctions. Then r is logarithmic in
the formula size. The [earlier low-first proof](BINARY.md) combines
matrix slots into a product of the four operations. The new
[octet ordering proof](../../../Rule30/SuccinctComplexDigits.lean)
gives their bits as one truth table, in increasing binary address order.

The last three address bits select a position in the octet. Use
a = 8n+5 states, including an invalid state that prints I. Store
one output bit for each state. For each successive four-bit digit
in outermost-first order, update each state's output to the previous
output of its successor under that digit. This precomposes the output
function with the layer transition. It realizes exactly the low-first
table evaluation. A final k-bit lookup chooses the matrix slot.
No step evaluates the truth of a quantified subformula.

The [selector](../../../Rule30/SuccinctComplexMux.lean) uses
6·2^d−4 NOR gates for a d-bit lookup. The
[bank](../../../Rule30/SuccinctComplexBank.lean),
[composition](../../../Rule30/SuccinctComplexReader.lean) and
[printer](../../../Rule30/SuccinctComplexPrinter.lean) give the
following exact counts.

~~~text
k = 5+2r
m = 4q+k+3
g = 2 + 44a + 92aq + (6·2^k−4)
~~~

The [code bounds](../../../Rule30/SuccinctComplexCost.lean) put
e = 3m+4g+2 and D = (g+m+2)(50+4e)+50+8e. Before field substitution
the two descriptions together use at most D bits. After substitution
the **two raw word codes together** use at most 287,580D+19,360 bits.
Each literal becomes a fixed block. Each repetition retains its count,
and concatenation order is reversed to put the physical cells in
increasing site order. Computing the circuit and the padding lengths,
then printing the codes, takes polynomial time. For example one can
scan every wire against every later gate with O(m+g+1)-bit arithmetic
and print all the fixed blocks in O((m+g+1)³) elementary bit operations
after constructing the circuit. The [end theorem](../../../Rule30/SuccinctComplexCompiled.lean)
proves the answer directly for all formulas with variables in Fin n.

The expanded width is 9,622 + 95,860R. The number of ticks is
6,792 + 67,800R. Each may be exponential in the compact parameters.
The hardness deduction uses the standard PSPACE-completeness of
quantified CNF. Lean verifies the compilation, counts and the
physical answer.

## Upper bounds and scope

For the timed template, parse both trees and reject unequal lengths
or malformed widths. Stream from east to west, checking the two
headers, every pair of records and both final fields. Maintain one
five-state label. A stack of binary repetition counters, a position,
the fixed record buffers and the label need only polynomial space.
This also works when the template is promised. For the NOR circuit
version one can instead enumerate input addresses, evaluate the
circuit once per address and update the same label.

Removing the template test preserves the lower bound for arbitrary
overlays with supplied binary time and site. Their general upper
bound here is exponential time by explicit cone simulation. An
arbitrary decoded row need not admit the five-state summary.

The enable mask is an additional word. There is no claim that the OR
of both has a polynomial-size **single** repetition tree. A [separate two-sheet construction](SUCCINCT_FIRST.md) supplies
a complete stationary receiver. Its **first** report is PSPACE-complete
on that checked layout. Later reports remain unrestricted. These
results leave open physical feedback for an unbounded computation,
halting detection and L-hardness for polynomial-size explicit cones.

## Reproduction

~~~sh
make orbit_fast
LEAN_NUM_THREADS=1 lake build Rule30.SuccinctComplexCompiled
python -m unittest tests.python.general.test_complexity_succinct_complex
python -m research.general.complexity.succinct_complex x all:x --replay --backend avx512
python -m research.general.complexity.succinct_complex x exists:x --replay --backend avx2
~~~

The [executable compiler](succinct_complex.py) gives 12 address bits,
1,958 NOR gates and a physical width needing 7,886 binary digits for
each example. It checks distant pins without printing the patch.
The [tests](../../../tests/python/general/test_complexity_succinct_complex.py)
compare every octet address of small quantified formulas with the
independent mixed-radix tables.

The optional physical replays use separate small patches. Both AVX
backends gave 1, 1, 0 at tick 277,992 and site −115,069 for
(data, enable) equal to (0101,1011), (0001,1011) and (0101,1111).
Changing disabled data leaves the answer unchanged. Enabling that
record changes the answer. With pulses at records 0, 2 and 4 of
eight records, the data 01001111 and 01000111 gave 1 and 0 at tick
549,192 and site −227,309 on both backends. The full quantified runs
are covered by the proof.
