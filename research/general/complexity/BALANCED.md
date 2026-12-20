# Logarithmic-depth circuits in one Rule 30 orbit

The [unsigned variant](POSITIVE.md) strengthens the input restriction to
constants and uncomplemented bits. The construction on this page also
supports [prediction from address tables](ADDRESSED.md).

**Result.** Central-cell prediction for Rule 30 is NC¹-hard under
nonuniform projections with constants, copies and complements. For
each circuit we choose a clock and a row template **before** seeing
the input. Each cell in the template reads at most one bit. Fill the
template, start once, run Rule 30 and take the central bit. There is
no circuit evaluation in the encoder and no state decoding at the end.

This is a lower bound. We do not have an NC¹ upper bound or a proof of
P-completeness. The horizon grows with the circuit. A finite circuit
of any size still has a last gate, unlike a program that can keep
allocating memory until an unknown stopping time.

## Exact statement

Write PRED(t) for the function on 2t+1 ordinary bits obtained by
applying Rule 30 for t ticks and reading the center. Use a circuit
of depth d with two-input AND and OR, one-input NOT, copy gates,
constants and arbitrary fan-out. Then there are

* a time t ≤ 78,528 · 4ᵈ,
* a length 2t+1 word w over 0, 1, xᵢ and ¬xᵢ,

such that **PRED(t)(w(x)) equals the output of the circuit on x for
all x**. Both sides of this finite word may start blank. Any values
outside the word give the same result by locality.

For a family with 2ᵈ ≤ nᶜ the time bound is 78,528 n²ᶜ, interpreting
the exponent as 2c. One can take n to be the input length plus two.
This includes all bounded-fan-in logarithmic-depth circuits, hence
NC¹. In particular AC⁰, ACC⁰ and TC⁰ computations are covered by
their standard inclusions in NC¹. The bound concerns the compiled
**physical** word. No exponentially long word is hidden behind a
short description.

[Lean checks the circuit theorem](../../../Rule30/ComplexityCircuit.lean).
It permits identical inputs to many gates and many uses of a gate
output. We expand the designated output to a formula. Copy and
NOT add nothing to its binary depth, and OR costs one binary level
by De Morgan. The expansion duplicates shared logic. At greater than
logarithmic depth the resulting bound may cease to be polynomial.

## A clock that ignores data

The [two raw commands](../../bobbin/logic_return/Prime.md) act as
permutations X and Y of five markers. X costs 690 cells and Y costs
2,018. Each can also add a number of twelve-tick pulses depending on
the **incoming state**. This is a problem for fixed-output prediction.
The answer might arrive at a time that itself requires knowing the
computation.

The following four words solve it. Read each from left to right, in
execution order. Each final column lists the destinations of 0 to 4.

| Operation | Raw commands | Destinations |
| --- | --- | --- |
| I | `XXXXXXXXXXYXYXYXYXYX` | 01234 |
| A | `XXYXXXXYXXXYYXYXXXXX` | 31024 |
| B | `XXYXXYXXXYXXYXXXXYXX` | 21430 |
| C | `YXXXYXXYXXXXYXXYXXXX` | 23014 |

Each word has fifteen X and five Y. For **each** of the five possible
incoming states, **each** word adds 1,227 pulses. Thus a slot consumes
exactly 20,440 cells and 14,724 ticks. The idle operation costs as much
as the other three. These properties can be rediscovered by enumerating
the 15,504 placements of the five Y commands, accumulating five delays
per placement and keeping only the words whose five delays agree.

A, B and C generate the sixty elements of A₅. The six cycles needed
for the construction have short representatives ACB, CABB, BCAB, BAC,
AACB and CBA, paired with their inverses. The [block proof](../../../Rule30/ComplexityBalanced.lean)
checks these six actions individually. It does not assume that the
permutations generate the group.

## How an AND becomes a single cell

Use the width-five construction behind
[Barrington’s theorem](https://doi.org/10.1016/0022-0000(89)90037-8).
For a formula f and a chosen cycle q, the compiler can apply q if f
is true and identity otherwise. A variable selects between a cycle
and equal-cost idle slots. To combine g and h, choose cycles u and v
whose commutator is q. Run g with u, h with v, g with the inverse of
u, then h with the inverse of v. If either formula is false the
remaining operations cancel. If both are true the result is q.
Changing the target cycle and adding a constant suffix handles
complementation. The final program applies a five-cycle on **false**.
It begins in state 2 and returns to 2 precisely on true.

The [compiler proof](../../../Rule30/ComplexityFormula.lean) gives
3s+4 ≤ 16 · 4ʳ for s slots and binary formula depth r. On the
[physical board](../../../Rule30/ComplexityPhysical.lean) the
starting marker costs twelve cells. At tick t = 14,724s + 2 and site
t − 11 − 20,440s one cell is high exactly in state 2.
[Local wiring](../../../Rule30/ComplexityWiring.lean) proves that a
different selection cannot shift any other slot. Each individual bit
therefore has one of four possible dependencies on a chosen input,
including the two constants. [The projection theorem](../../../Rule30/ComplexityNCOne.lean)
centers this observation, clips to the light cone and proves the
exact result for every assignment, including the empty program.

## Replay

```sh
make orbit_fast
python -m research.general.complexity.balanced 'a&b' --high a b
python -m research.general.complexity.balanced 'a&b' --high b
python -m research.general.complexity.balanced '(x&y)|(~z&t)' --size
python -m unittest tests.python.general.test_complexity_balanced
lake build Rule30.ComplexityCircuit
```

AND compiles to 17 slots. The patch is 347,492 bits wide. Read site
−97,181 at tick 250,310. The first replay gives one, the second
zero. The tests also pass the 500,621-bit centered word by itself
to the [accelerated runner](../orbits/orbits.py) for all four inputs.
A separate permutation interpreter checks the result after the run.
The construction emphasizes provable scaling. Smaller practical
examples can use the [direct literal compiler](../../bobbin/relay/TWENTY_THREE_LOGIC.md).
