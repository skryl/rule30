# One base-six scan per two-counter instruction

An arbitrary finite program can advance both registers with a
left-to-right finite-state transducer. Its alphabet consists of one
letter for each program label and six digit letters. The initial word
is finite with a zero tail. A halt label on the diagonal is equivalent
to halting in the source program. These statements are about the
**target transducer**. The [seven-tick Rule 30 update](../tile/README.md) implements
the digit operations in parallel on one finite row. Autonomous
repetition remains open.

## The register

Pack X and Y as N = 2^X · 3^Y and put the least significant digit
first. The [prime reduction](../../two/quotient/README.md) makes X zero exactly
when N is odd, and Y zero exactly when 3 does not divide N. The low
base-six digit answers both questions. Reading the current label and
that digit fixes the next label and one of five modes. A failed
decrement selects the zero exit and leaves the data alone. A halt
keeps its own label and data.

Let a, b, c be the lower neighbor, current digit and higher neighbor.
Use 0 beyond either end and integer division in the table.

| Mode | New digit |
| --- | --- |
| Keep | b |
| Multiply by 2 | 2(b mod 3) + ⌊a/3⌋ |
| Multiply by 3 | 3(b mod 2) + ⌊a/2⌋ |
| Divide by 2 | ⌊b/2⌋ + 3(c mod 2) |
| Divide by 3 | ⌊b/3⌋ + 2(c mod 3) |

The [digit lemmas](../../../Rule30/TwoSix.lean) prove these identities for all
positions. [One step](../../../Rule30/TwoSixMachine.lean) and [finite
iteration](../../../Rule30/TwoSixRun.lean) follow. Start with digit 1, multiply
by 2 X times and by 3 Y times, retaining a new high digit at each step.
Thus X + Y + 1 digits always suffice at installation. Each instruction
adds one slot, including a possible zero.

## The timing

The [scan](../../../Rule30/TwoSixSignal.lean) uses at most 1 + M + 5 · 36
states for M labels. In idle it passes over leading zeros. A label
makes it emit zero and remember that label. The first digit makes it
emit the new label and save the mode and digit pair (0,b). Each later
digit c lets it emit the table entry and replace (a,b) by (b,c).
A missing high digit is always zero.

After k turns, positions below k are quiet. Position k is precisely
the label of the k-th source configuration and all subsequent digits
represent its two registers. The [diagonal proof](../../../Rule30/TwoSixDiagonal.lean)
covers every k and every position, so testing for a halt label at
(k,k) has no false positives at any turn.

An [alternative presentation](../../../Rule30/TwoResidue.lean) absorbs the
label q into Z = M · N + q, with 0 ≤ q < M. The residue of Z modulo
6M recovers q and the low digit. Each nonhalting residue row sends
6M · k + r to A · k + B, where A/M belongs to {2,3,6,12,18} and
0 ≤ B < A. The [trajectory](../../../Rule30/TwoResidueRun.lean) and [row
bounds](../../../Rule30/TwoResidueShape.lean) hold for arbitrary finite tables.

## Why direct copying fails

In the [actual Rule 30 diagonal model](../../../Rule30/Diagonal.lean) each
letter is a pair of bits. Each turn has a prefix-local inverse, so
two words first differing at position i first differ there after any
number of turns. Suppose a word returns *exactly* after t turns and
discarding its first d letters, with d positive. Its first d letters
determine the rest. Otherwise the first difference between two such
words would have to move by d. There are therefore at most 4^d
[exact returns](../../../Rule30/TwoSixCapacity.lean) for fixed t and d.

Even allowing the timing to depend on the entire configuration, if
t < T and 1 ≤ d ≤ D then at most T · D · 4^D distinct words can
return. A one-label program testing X and jumping back on both exits
fixes every configuration with X = 0, including infinitely many
different Y. Consequently no injective encoding restores the exact
active suffix for all instructions this way. The [bounded-menu
theorem](../../../Rule30/TwoSixLimit.lean) allows arbitrary discarded letters.
It leaves room for multiple physical representations of the same
state, partial readout, unbounded shifts or other geometries.

## Replay

```sh
python3 -m research two_six 2 1
python3 -m research two_six 1 0 --grow --steps 12
python3 -m unittest discover -s tests -p test_two_six.py
```

The first run uses the four-label program from [the arithmetic replay](../../two/quotient/README.md).
It starts at 12, written as 0,2 followed by zeros. The consecutive
magnitudes are 12, 6, 18, 9, 27, 27 and 9. The repeated 27 is the
failed X decrement. Label 3 first appears at turn 6, letter 6,
counting from zero. The second run alternates two increments and
keeps moving the label to the right. The code uses the integer
6 + q for a label to distinguish it from every digit.

[The cross-check](../../../tests/crosscheck.py) compares Lean and Python on
all 24 rows of the scalar machine, seven finite register words and
the first 17 letters of each of seven signal rows. [The unit tests](../../../tests/python/two_six/test_two_six.py)
also cover all 169 two-label programs on eight starts, all 216
three-digit neighborhoods in all five modes, and 200 growing steps.
