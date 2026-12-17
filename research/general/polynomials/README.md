# A Rule 30 verifier for integer polynomials

[Check a product at site zero](https://rule30.computer/#circuits?demo=programs&mode=product&word=%2B--)

Give the compiler an expression and a sign word for each variable.
A plus contributes 1, a minus contributes −1 and a dot contributes 0.
Use `1`, addition, subtraction, negation and multiplication, at arbitrary
depth. For each input the compiler builds one finite patch on blank
backgrounds. At a scheduled tick **site 0 is low exactly when the
polynomial is zero**.

The expression tells the compiler how to copy and arrange packets.
The sign words supply choices of fixed-size blocks. The tick and origin
depend only on the expression and the lengths of the words.

## Try it

```sh
make orbit_fast
python3 -m research polynomial 'x*y-z' x=+ y=- z=-
python3 -m research polynomial 'x*y-z' x=+ y=- z=+
```

| Quantity | First input | Second input |
| --- | --- | --- |
| Equation | 1 × (−1) = −1 | 1 × (−1) = 1 |
| Initial patch | 444,645 cells | 444,645 cells |
| Tick | 294,564 | 294,564 |
| Sites −8 through 7 | `0000100001001001` | `0000100011100001` |
| Site 0 | 0 | 1 |

The two answers are standard trits. They can be used by a
[follow-on program](../zero/README.md). The AVX-512, AVX2 and scalar kernels of
[native/orbit_fast.cpp](../../../native/orbit_fast.cpp) store consecutive sites in each word.
They update the required light cone in the frame moving right, including
cross-word carries, without injecting data. The Python fallback uses
arbitrary-precision integers.

Costs grow quickly. `--size` computes the packet count for the square
before the three-way repetition, and the tick, without constructing a
seed. For example, the following estimates 272,482,980 ticks.

```sh
python3 -m research polynomial 'x*x+y*y-z*z' x=+++ y=++++ z=+++++ --size
```

## Turning a trit into arithmetic

A [weighted packet](../weighted/README.md) normally takes 216 ticks. Measure
extra time in units of 12 ticks. Say a block represents `z` if it
preserves each of the three starting trits and its three extra times
are `(0,z,−z)`. The six commands `BPBNAB` represent 1. Concatenating
two such blocks adds their values.

A swaps trits 0 and 1. B swaps 1 and 2. Wrapping a block `U` with B
on both sides exchanges the second and third components, so the block
now represents `−z`. In general a word of swaps before `U` and the
reverse word after it permute the three components. That gives three
ways to use two copies of `U` and eight swaps.

| Input sign | Commands in execution order | Extra times |
| :---: | --- | --- |
| `+` | `A U A   ABA U ABA` | `(0,z,−z)` |
| `−` | `AB U BA   BA U AB` | `(0,−z,z)` |
| `.` | `AA U B U B AA AA` | `(0,0,0)` |

Repeat this choice once per sign. The result represents `z` times the
signed total. In the general compiler a subexpression is a function on
blocks. Addition concatenates its two results. Multiplication composes
the functions. This works even when the input to the function is itself
a compiled block. Starting at the six-command unit gives a block for any
expression `P`.

Compile `P × P` so the final delay is nonnegative, then apply the
[scheduled zero test](../zero/README.md). Start the physical register in state 1.
After a translation of the initial patch, bit 8 of the resulting
16-cell trit lands at the origin.

## Exactly what the universality connection gives

The Davis–Putnam–Robinson–Matiyasevich theorem says every computably
enumerable set has a Diophantine representation. In particular there
are a **fixed** polynomial `P` and a fixed number of witness variables
such that a machine with code `x` halts exactly if some tuple of natural
numbers `y` satisfies `P(x,y) = 0`. See James P. Jones,
[Universal Diophantine Equation](https://doi.org/10.2307/2273588),
*Journal of Symbolic Logic* 47 (1982), 549–571.

Use unary plus words for these natural numbers. Applying the construction
to that fixed polynomial makes the following family question undecidable.

> For this input x, does there exist a finite witness tuple whose
> compiled Rule 30 seed has a zero at the origin at the prescribed time?

The witness ranges over initial configurations. Each individual verification
is finite and decidable. An external enumeration of those configurations
would perform the search. A proof of Turing universality under the
[project's criterion](../../project/proof_plan/README.md) needs a single effectively encoded
row to carry on the unbounded computation itself. This distinction also
matters when interpreting the complexity of the compiler, which can make
many copies of each unary variable.

## Proof boundary

* [Polynomial.lean](../../../Rule30/Polynomial.lean) proves the packet arithmetic,
  the length recurrence, finite support and physical zero test. In
  `decide_zero` any certified packet list may follow.
* [Diophantine.lean](../../../Rule30/Diophantine.lean) proves the fixed-site test
  on ordinary natural tuples. `reduction` takes a Diophantine
  representation as its hypothesis. The cited representation theorem
  is external to Lean.
* [tests/crosscheck.py](../../../tests/crosscheck.py) compares the literal Lean
  and Python packet strings before and after squaring. The independent
  tests include direct Rule 30 trajectories with both answers.

```sh
lake build Rule30.Diophantine
make orbit_fast
python3 -m unittest tests.python.general.test_orbits tests.python.general.test_polynomial
```
