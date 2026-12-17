# Arbitrary Boolean formulas from individual input cells

[Try the physical switch](https://rule30.computer/#circuits?demo=programs&mode=five&word=B&state=0)

A compiler for Rule 30 accepts any finite Boolean formula built from
variables, false, NOT and AND. Each initial cell is either a constant
or a **literal copy of one input variable**. A variable may occur at
many sites. The positions, both zero backgrounds, the time and the
single output cell all depend only on the formula.

For any two subformulas the compiler can combine their answers with AND,
even when both subformulas depend on several variables. Rule 30 computes
the result on one orbit. The encoder does not evaluate subformulas.

[FiveFormula.lean](../../../Rule30/FiveFormula.lean) proves the result in
`Formula.physical`. Theorems `simple`, `literal` and `finite` verify
the restriction on all initial cells, the location of every raw input
copy and the finite support. The computation has a five-state register.
The elapsed time grows as a tower of powers of two with the number of
instructions. This is a theorem about finite computations with a fixed
sampling time, and supplies no undecidable reachability test.

## Three physical instructions

In the table, the first cell in physical order is the low bit of the
integer. An instruction occupies 18 bits plus a large blank gap. The
five register words, in order, have integer codes 12, 16, 19, 24, 27.
At a checkpoint, read five adjacent cells in increasing site order.

| Instruction | Initial code | From 0 | From 1 | From 2 | From 3 | From 4 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 39168 | 4 | 1 | 3 | 2 | 0 |
| B | 194048 | 3 | 0 | 4 | 1 | 2 |
| C | 194304 | 1 | 0 | 4 | 3 | 2 |

B and C differ only at offset 8. Thus an instruction X can choose B or
C by putting an input bit at **one physical site**. All other cells
of that instruction are constant. The three commands together generate
all 120 permutations of the register, as checked by breadth-first search
in [five_pulse.py](five_pulse.py).

```sh
python3 -m research five_pulse --replay
python3 -m unittest discover -s tests -p test_five_pulse.py
```

For a direct one-gate demo, place the instruction at 0, the five-bit
register at 2048 and zeros elsewhere. Read the new register at tick
1028 starting at site 1025. The tests also vary five bits just after the
register. The demo uses 1024 as a shorter common return time. The formula
example follows the verified transition table, since its full row is too
large to store.

## How a formula becomes a program

The construction uses the width-five method of Barrington. Read the
program **right to left**, so writing UV means apply V and then U.
The program for a formula acts as the identity if false and as the
cycle R = (0 3 4 2 1) if true. A second version uses its inverse.

* For a variable, use ABXXABCXX, with four copies of that variable.
  The inverse version is BCXXAXBXA.
* For NOT, use the inverse version of the subprogram followed in
  execution order by R. ABABC implements R, BBABBA its inverse.
* For AND of F and G, let U = CFC and V = AGA. Run the word
  U V U⁻¹ V⁻¹. This is the identity if either operand is false.
  If both are true the two conjugated cycles give exactly R.
  Exchange U and V for the inverse version.

Lean checks these identities on all five starting states and both truth
values. The full word for a formula of depth d has at most
12 × 4^d − 3 instructions. Start in state 0. False leaves 0 and true
gives 3. Bit 4 of the resulting five-cell word is the desired answer.

## From the finite checks to one physical orbit

Use coordinates moving one cell right per tick. A cell at index j holds
the physical site j+t at tick t. Its next bit is its old bit XOR the OR
of its two neighbors on the right.

Start with m = 3. Place the leftmost instruction at index 0. For each
instruction in physical order, use the following recurrence.

```text
T = 2^(17+m)
D = 2T−5
next instruction position = current position + D
next m = m+D
```

After all instructions place the initial register five sites beyond the
next instruction position. Take t to be the sum of the T values. At
tick t+4 the final register begins at site t+1. For a formula the
single output cell is t+5. Every intermediate register also appears
on this orbit by [FiveRun.checkpoint](../../../Rule30/FiveRun.lean).

An instruction receives a pulse from its right, starting at index 2T
relative to the instruction. The pulse becomes a canonical word after
four ticks in a blank region and then repeats every two ticks while
moving left at speed one. Its unknown right continuation is harmless.

1. Without this pulse, the 18-cell instruction and all m earlier
   cells return exactly after T ticks by the right-moving period bound.
   With the pulse, all negative indices are still unchanged at that time
   by the light cone.
2. Ten ticks before the return, the low twenty cells are a known
   preimage of the instruction. The incoming canonical pulse then starts
   at index 20. Lean checks the next ten ticks for every command,
   every state and every five-bit continuation.
3. The result begins with five zeros and a new pulse. Another four
   ticks of free travel give the output word. The restored earlier
   region is already the complete input for the next instruction,
   including the blank space for this travel.

[FivePulse.lean](../../../Rule30/FivePulse.lean) proves this transition.
[FiveRun.lean](../../../Rule30/FiveRun.lean) composes it for every command list.
No checkpoint involves a reset or an intervention.
