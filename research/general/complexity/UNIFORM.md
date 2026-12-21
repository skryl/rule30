# Uniform wiring for ordinary Rule 30 prediction

**DLOGTIME-uniform NC¹ reduces to prediction of one Rule 30 cell by
DLOGTIME-uniform positive projections.** Each initial cell is a
constant or an uncomplemented copy of one input bit. The encoder can
name that bit or constant in logarithmic time from just the input
length and the requested cell index, both in binary.

For the target problem PRED, supply a binary word of length 2t+1 and
read the center after t ticks. The word contains the whole dependency
cone. An arbitrary explicit row can be predicted in P. We have no
matching upper bound of NC¹ for arbitrary rows.

There is a restricted problem for which the bounds meet. Supply a
binary command word, using exactly the fixed header and two physical
fields in [the unsigned compiler](POSITIVE.md). Predict the cell that
tests return to state 2. **This binary word language is NC¹-complete**
under the same uniform projections. The upper bound follows by
multiplying the constant-size transition tables in a balanced tree,
padding with identity maps to a power of two. The lower bound below
already applies before expanding commands into cells. Each command
goes to just one position in the raw row.

## The physical instruction set

For m commands, t = 12 + 6,780m. Number the initial cells from the
west, starting at zero. Command i goes to

    3,030 + 9,586 (m − i − 1),    0 ≤ i < m.

Every other cell depends only on m and the position. The two command
fields differ in just that one cell. [Lean proves the installation,
the pin coordinates and the output bit](../../../Rule30/ComplexityRegular.lean).
The readout is high exactly when the binary word takes the initial
state 2 back to state 2.

## Equal-size subtrees

Take a complete binary NAND tree of depth d. Leaves are constants or
variables, optionally negated. Every internal node visits its children
in the order left, right, left, right. Its four children in the
**command sequence** have equal lengths, including when their values
are different. A finite table selects how to interpret each visit.
A leaf visit emits 18 commands. There are 4ᵈ visits for 2ᵈ original
leaves and no extra commands in between. Thus

    m = 18 · 4ᵈ,       t = 12 + 122,040 · 4ᵈ.

Each of the [90 modes](../../../Rule30/ComplexityUniformData.lean)
specifies two permutations, one for false and one for true, four
successor modes, and a mode for inverting a literal. A mode implements
a chosen five-cycle on true followed by a fixed permutation on both
outcomes. A commutator of two cycles acts only when both children
are true. Putting a compensating permutation in the fourth visit
implements NAND without a separate trailing instruction. Inverting
a leaf swaps the permutations. This changes the constant commands,
so all occurrences of the variable itself retain their original sign.

The [generator](uniform.py) searches words over 0, 1 and X. At length
18 it finds all 120² pairs of five-state permutations. At most four
copies of X are needed for each of the 90 modes used here. Lean
checks the selected words against the physical actions for both
values and all five states. It checks every NAND transition and
the root test. [Induction on the tree](../../../Rule30/ComplexityUniformTree.lean)
proves the result at every depth. The proof does not depend on
completeness or optimality of the search.

## Following one address

1. Test the coordinate against the header and the field boundaries.
   If it is a data port, extract command index i.
2. Divide i by 18, reserving the remainder for the position within
   the leaf word. Write the quotient in exactly d base-four digits.
3. Start in mode 88. Each digit selects one successor. Its low bit
   chooses the left or right edge of the original NAND tree.
4. Find the literal on that one path. Apply the final mode, its
   optional inversion and the reserved remainder to select a constant
   or the original input name.

[Random access](../../../Rule30/ComplexityUniform.lean) gives the same
command as materializing the whole sequence. This already suffices
when the source has a fast literal selector. We also give such a
selector for the standard alternating-machine model of uniform NC¹.

## From alternating logarithmic time

Use a fixed alternating random-access Turing machine with two successors
per step, padded to exactly T steps, and a Boolean terminal test. A
deterministic step duplicates its child. The machine may query a symbol
q each step. Write C₀ and C₁ for the two possible successor computations,
each combining two child values by OR (existential) or AND (universal)
according to the state and the hypothesized query result. The value is

    NAND(NAND(¬q, C₀), NAND(q, C₁)).

Each C uses two more NAND levels. OR duplicates the two inputs inside
the two inner NANDs. AND duplicates the inner NAND itself. Fill the
query arms with repeated copies of the literal, toggling polarity per
level. The whole tree has depth 4T and the time is exactly
**12 + 122,040 · 256ᵀ**. [Lean proves this simulation and the
clock](../../../Rule30/ComplexityAlternating.lean).

For a leaf lookup, consume the path in groups of four bits b, c, x, y.

* If c is zero, return the current query, negated when b is zero.
  The remaining padding has even depth.
* If c is one, assume the answer b and follow successor x for an
  existential step or y for a universal step.
* At the horizon use the terminal test.

[The lookup proof](../../../Rule30/ComplexityAlternatingAddress.lean)
establishes this rule for all paths. [The final theorem](../../../Rule30/ComplexityUniformAccess.lean)
composes it with mode selection, the actual pin layout and one Rule 30
run. Its machine interface quantifies over configurations, read
addresses and successor functions. The source machine supplies all
three. They are independent of the input values.

## Uniformity and scope of the proof

Use the standard ALOGTIME characterization of DLOGTIME-uniform NC¹,
as in Barrington, Immerman and Straubing,
[On uniformity within NC¹](https://doi.org/10.1016/0022-0000(90)90022-D).
Choose T = c ⌈log₂(n+2)⌉ for the fixed machine. This gives a polynomial
number of physical cells and ticks. For the uniformity convention here,
the projection algorithm takes n and an output index in binary and
returns a constant or one binary input index in O(log(n+2)) time on a
deterministic multitape machine. It can also give the length in that
time.

The numbers above have O(log(n+2)) bits. Fixed shifts, addition,
subtraction, multiplication and division by the displayed constants
take linear time in their bit lengths. One division gives the entire
base-four path, so there is no need for a wide division per level.
Mode updates are finite table lookups. Simulate one ordinary work-tape
transition per four path bits using the hypothesized answer b. This
does not require scanning the address tape at every step. Resolve the
query index only once, if a query leaf is reached. A read outside the
input can be a fixed constant. If the machine distinguishes an
endmarker, split the read into a validity bit and a data bit in two
steps. Both are resolved at their own query leaves. Hypothetical
branches on inconsistent answers are harmless because the selector
uses only the actual answer. The terminal test is the final control
state. This supplies the claimed uniform time bound.

The complexity-theoretic characterization and this multitape time
accounting are mathematical arguments. Lean proves the finite
combinatorics, simulation, address identity and physical evolution.
The Python implementation illustrates the lookup, with no claim that
its arbitrary-precision operations implement the multitape time bound.

The reduction still chooses a finite time from the source size.
An intrinsic halt signal for an unbounded computation remains open.

## Replay

```sh
make orbit_fast
python3 -m research.general.complexity.uniform 11 --check
python3 -m research.general.complexity.uniform 0111 --flip 1000
python3 -m research.general.complexity.uniform 0111 --lookup 3030
python3 -m unittest tests.python.general.test_complexity_uniform
lake build Rule30.ComplexityUniformAccess
```

The first NAND is zero. The four-leaf example negates the first
input at the gate, so both child NANDs are zero and the root is one.
The AVX-512 replay checks the latter at tick 1,952,652 using 3,905,305
initial cells. The tests include every input of the two-leaf tree,
every pair in the generator, a depth-2,000 single-port query and an
alternating example whose choice between AND and OR depends on its
first input.
