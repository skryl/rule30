# Two arbitrary Boolean gates at one site

For **any** two Boolean functions G and F, choose one initial word and
one encoding for each input. The choice is independent of the values
A, B and C. On every assignment, site 296 computes

    X = G(A,B)
    Y = F(X,C)

on **one Rule 30 trajectory**. The second computation uses the actual
cell that holds X. Changing only that cell to either value V gives
F(V,C) and preserves the new input. A fixed detector can report just
the final one, with no clock or external stopping rule.

[Run two NANDs](https://rule30.computer/#circuits?demo=growth&mode=gatepair&t=11489)
· [Flip only X](https://rule30.computer/#circuits?demo=growth&mode=gatepair&flip=1&t=11489)
· [Try XOR then implication](https://rule30.computer/#circuits?demo=growth&mode=gatepair&word=6D&state=4&t=11489)

## Follow one bit

Choose the right word **1,886,975** and the five commands `11S1S`.
The [stationary scanner](../../compass/write/README.md) returns every 2,634 ticks.
Each command writes to site 296, loads a counter and restores the
controller. S samples the evolving data. The digits are literal writes.

| Tick | Command | Ordinary run | Copy with one change |
| ---: | --- | --- | --- |
| 953 | Write A | 1 | 1 |
| 3,587 | Write B | 1 | 1 |
| 6,221 | NAND(A,B) | 0 | 0, then changed to 1 |
| 8,855 | Write C | 1 | 1 |
| 11,489 | NAND(X,C) | 1 | 0 |

The comparison has a second realization with **no edits**. Replacing S
with I in the third position gives `11I1S`. At tick 6,221 the resulting
row is identical to the first one everywhere except site 296. The
equivalence holds on the entire infinite line.

Try the same change with C = 0. Both final answers are one. This is
exactly when the second NAND should ignore its first operand.

## How the compiler chooses the row

The compiler has eight starting words. For each, the table gives the
two raw truth tables in hexadecimal, indexed by `2A+B` and `2X+C`
respectively. The least significant bit is the answer at 00.

| Starting word | First gate | Second gate |
| ---: | --- | --- |
| 1,886,975 | 7 · NAND | 7 · NAND |
| 29,970 | 7 · NAND | D · C implies X |
| 308,532 | 7 · NAND | 9 · XNOR |
| 124,535 | E · OR | A · copy C |
| 7,533 | 6 · XOR | B · X implies C |
| 14,823 | 6 · XOR | D · C implies X |
| 326,553 | 6 · XOR | 9 · XNOR |
| 2,178,610 | 6 · XOR | A · copy C |

The interactive lab keeps its original opcode convention `A+2B`.
It swaps truth-table bits 1 and 2 when calling this compiler. For
example, implication from X to C is D in the lab and B in this table.

For each requested pair, the [compiler](scanner_chain.py) tries four
choices for each input separately. It can keep it, complement it, set
it to zero or set it to one. Each sample can also be inverted. The
intermediate value **always** enters the second gate directly, without
a recoding step. The first sample already holds the requested G(A,B).
No step of input preparation can look at two operands together.

The [Lean theorem](../../../Rule30/CompassCompiler.lean) checks the 256 choices
in two parts. First `certified` checks all eight physical devices via
the exact packed update. Then `recipes` checks the tiny input and output
maps. The following three results state what a reader sees.

* `compiler` proves both physical answers for arbitrary G and F.
* [Valid.causal](../../../Rule30/CompassChain.lean) proves the result of replacing
  only the first answer. For either V, the encoded C still arrives
  2,634 ticks later. F(V,C) follows 2,634 ticks after that.
* [detected](../../../Rule30/CompassCompiler.lean) uses the trailing commands
  SI. They occur consecutively only after the final answer. A detector
  at sites −4,972 through 296 fires if and only if the tick is 11,489
  **and** the answer is one. A zero answer is silent forever, even when
  all three incoming writes are ones.

The finite program starts on the same period-101 left stock in its
original phase with a blank right tail. Only a finite middle patch
changes. The timing and causal statements hold with and without
the trailing label. The browser computes the dependency cone of the
five commands on the labelled row.

## Reproduce the checks

```sh
make scanner_search orbit_fast
python3 -m research scanner_chain 77 111
python3 -m research scanner_chain 77 111 --flip
python3 -m research scanner_chain 77 111 --invert
python3 -m research scanner_chain --verify
python3 -m research scanner_search --chain 7 7 1886970 1886976
lake build Rule30.CompassCompiler
```

The [search runner](../../../native/scanner_search.cpp) uses the same scalar, AVX2
and AVX-512 kernels as the [prefix search](../scanner_search/README.md).
The last two arguments to `--chain` are a half-open interval. The two
table numbers are decimal. At the first gate the search rejects any
word that fails a single input. At the second it branches over both
values of X for every A and B and tests both values of C.

The independent replay executes all 2,048 combinations of instructions
and inputs three ways. It checks the ordinary program, a diagnostic flip
and a program that inverts the first answer. In all 6,144 cases
the physical readings agree.

## What remains

There are five computational commands here. The scanner itself can
operate indefinitely, but after these five commands its right word
has changed. The proof gives no rule for interpreting that word as
another device from the table. We still need a way to continue from
arbitrary reachable states and to address unbounded storage before
we can simulate a universal source machine.
