# One physical run from an address generator

A small table can describe a very long initial row. How hard is it
to predict one particular cell when the input is that table? Even
with just **four fixed binary fields**, two ways of reading the
addresses give the following classifications.

| Input to the predictor | Classification | Method |
| --- | --- | --- |
| Explicit field list | NC¹-complete under nonuniform projections on the encoded fields | Balanced product of five-state maps |
| Tables reading the most significant digit first | P-complete under logspace many-one reductions | Expand a layered circuit with shared gates |
| Tables reading the least significant digit first | PSPACE-complete under polynomial-time many-one reductions | Evaluate a quantified formula on one orbit |

The first upper bound is for the four-field language. For arbitrary
explicit binary rows we have an [NC¹ lower bound](BALANCED.md) and
a polynomial-time upper bound. The other two problems measure cost
against **the size of the description**. Their physical rows and
clocks may grow exponentially. No small-memory simulation in the
automaton or intrinsic halt detector follows from these results.

There is also a [game about possible starts](README.md#questions-about-many-starts).
In that problem each assignment gets its own run and a player chooses
bits. Here all choices are represented in **one** potentially very long
binary row. The fixed local rule combines their results.

The [binary construction](BINARY.md) obtains the same classifications
with a single input bit per command and with tables for every raw
cell of a specified timed template. It also provides an all-time
15-site alarm for the command-table versions.

## Problem definition

The alphabet is I, A, B, C. Each letter denotes one fixed
[20,440-cell field](BALANCED.md). The following input specifies a word.

1. Supply explicitly a nonempty finite state set, an initial state,
   and a letter for each final state.
2. Supply one full transition table per address digit. The table for
   digit i takes the current state and the digit to the next state.
   Use radix 13 except for the least significant digit, whose radix
   can be any positive explicitly tabulated number.
3. Enumerate addresses from zero in increasing order. Reset to the
   initial state for each address. Read its digits in the designated
   direction, including leading zeros, and print the resulting letter.
   Both versions enumerate the addresses in the **same order**.

Append the four constant letters CABB. Use the fixed 12-cell starter,
the fields in execution order going west, and zeros elsewhere. For
a generated word of length n read one ordinary Rule 30 cell at

* tick t = 14,724(n+4) + 2,
* site t − 11 − 20,440(n+4), translated to the origin.

The time is determined by the radices alone. No address generator
runs during the evolution. [Lean proves the physical observation](../../../Rule30/ComplexityPacked.lean)
for every finite word, even words unrelated to circuits. The upper
bounds below rely on this precise alphabet and observation. We do
not assert them for arbitrary compressed binary patterns.

## Four fixed sequences for gate composition

The identity permutation represents false and the five-cycle ACB
represents true. Run a word starting in **any** of the five states.
This convention lets us reuse it for any occurrence of that gate.
After a complete computation CABB undoes the cycle, making the
physical state-2 test high exactly on true.

| Gate | Thirteen actions |
| --- | --- |
| AND | `ALACRBCLBRAII` |
| OR | `ALARBALAARAAB` |
| NAND | `BLACRBCLBRACI` |
| NOR | `BLARABCLABRBA` |

L and R stand for the complete input words. All other actions are
constant letters. [The small table proof](../../../Rule30/ComplexityPacked.lean)
checks every gate, truth assignment and starting state. The new word
acts by the same two permutations. This gives a closed Boolean
calculus inside the fixed physical fields.

## High digits first

Reduce layered Boolean circuit value. Use one state per wire and
four constant states. At a gate, the digit chooses one of the thirteen
actions. L and R select the two input wires of the gate, and a
constant selects its own state. For a constant state, the first
child retains that state and the other twelve select I. At the
bottom an input outputs ACB or III and a constant k outputs kII.
A final radix-three digit picks the corresponding letter.

This produces 3 × 13ᵈ letters for depth d. One table per layer holds
references to previous wires. A logspace transducer can print each
entry by inspecting the gate and its two indices. The bottom table
needs just the input values. The [circuit reduction](../../../Rule30/ComplexityHigh.lean)
verifies the length and physical answer. It allows an output to be
used any number of times. The source circuit value problem is
[P-complete](https://doi.org/10.1145/990518.990519).
Layering is logspace computable by allocating a layer per gate in
topological order, copying already available wires by AND with
themselves. Unused wires can start at zero.

For the upper bound work backwards through the tables. For each
state store the effect of its entire remaining address subtree on
each of the five markers. Compose child effects in digit order.
The summary uses constant space per state. Consequently the answer
is computable in polynomial time in the tables. The same argument
applies to a straight-line concatenation grammar for the letters.
The tables above are a special case of such a grammar, which gives
P-completeness for that representation too.

## Low digits first

Reduce fully quantified Boolean formulas with a CNF matrix. Balance
the ANDs and ORs in the matrix so that its binary depth r is
logarithmic. First make a [slot program](../../../Rule30/ComplexityFormula.lean)
for its value. Each slot is a constant letter or one variable
selecting between I and one letter. This uses at most 4(1+4+⋯+4ʳ)
slots. With s slots append 5s+1 idle letters for a total of 6s+1.
The [size theorem](../../../Rule30/ComplexityQuantified.lean) bounds
this by 32 × 4ʳ. This is polynomial even before we exploit any
repeated address structure.

Use these slots as states. With m variables the complete alphabet
needs at most 4(1+2m) states. The least significant digit selects a
slot of the padded matrix. Each remaining digit corresponds to one
quantifier, beginning with the innermost.

* Use the AND sequence for a universal choice and OR for existential.
* At L or R, if the slot asks for this variable, resolve it with
  the value zero or one respectively. Otherwise preserve the slot.
* At a fixed letter, replace the slot by that constant.

A constant action consequently appears once per position in the
inner word. This works because A and B have order three, C has
order two, and the word length is always 1 modulo 6. Each added
layer multiplies the length by 13. Repeating the constant throughout
the inner word therefore implements that constant exactly once.

There are only thirteen choices per state and quantifier. The single
initial selection table and all subsequent transitions have polynomial
total description size. The explicit output has (6s+1) × 13ᵐ slots for
m quantifiers before the fixed suffix. [Substitution](../../../Rule30/ComplexityLow.lean)
and [the end-to-end theorem](../../../Rule30/ComplexityQuantified.lean)
prove that one central bit is the truth value of the quantified
formula. The reduction takes polynomial time. General quantified
formulas can be converted to quantified CNF by adding final existential
variables for gate values and enforcing their equations. The physical
proof uses the resulting formula and the ordinary quantifier semantics.

For the upper bound keep one address, the current generator state and
one five-state marker. Enumerate addresses, updating the marker after
each letter. A counter with the sum of the digit widths suffices.
The physical theorem proves this polynomial-space calculation gives
the same answer as the single orbit. The classifications use standard
complexity results on circuit value and quantified Boolean formulas.
Lean verifies the reductions and dynamics. It does not formalize the
complexity classes or their standard completeness theorems.

## Reproduction

```sh
make orbit_fast
python -m research.general.complexity.addressed x all:x --run --stream
python -m research.general.complexity.addressed x exists:x --run --stream
python -m research.general.complexity.addressed '(x&y)|(~x&~y)' all:x exists:y --stream
python -m research.general.complexity.addressed '(x&y)|(~x&~y)' exists:y all:x --stream
python -m unittest tests.python.general.test_complexity_addressed
lake build Rule30.ComplexityHigh Rule30.ComplexityQuantified
```

The first two runs use the ordinary accelerated Rule 30 engine. Both
have 251 fields and 3,695,726 ticks. One reports zero and the other
one. The last two commands check the five-state products only. Everyone
can be matched by a suitable y, while no single y matches both x values.
These larger inputs each describe over 1.5 billion physical cells.
Use `--run` only when the displayed expansion is manageable.
