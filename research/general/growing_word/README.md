# An indefinitely rewritten word on fixed periodic backgrounds

Load any finite word over the digits 0, 1, 2, 3. A Rule 30 orbit rewrites
it, adds four digits and repeats. Every output is an input to the following
pass. After seven passes, the **entire physical row** is the original
compiler's encoding of the new word, shifted seven sites right. The only
backgrounds are a fixed period-14 left tail and zeros on the right.

The pass is one particular reversible scan with a fixed growth rule. We can
program the initial data, and a related 22-cell layout lets any of the
sixteen gates choose which repeated block is emitted. The register at the
end then carries the same decision indefinitely. The missing step is a way
to use the growing data to select a general sequence of computations.

## A replay

```sh
make diagonal_fast orbit_fast
python3 -m research diagonal --word 1023 --steps 7
python3 -m research diagonal --gate 711
python3 -m research diagonal --gate 711 --flip 1
python3 -m research diagonal --search
```

The native programs dispatch to AVX-512, AVX2 or scalar code. The first
command after the build checks the indicated digit pairs in their full
causal cones. Every seventh pass it also compares a single physical row
to a fresh encoding, including a full period on its left and the first
blank to its right. The encoder is used only for comparison.

| Pass | Length | Rewritten word |
| ---: | ---: | --- |
| 0 | 7 | `1023301` |
| 1 | 11 | `33101123122` |
| 2 | 15 | `103322103133122` |
| 3 | 19 | `3301312303012133122` |
| 7 | 35 | `33222123203121321221211212012133122` |

The word ends in a 3 delimiter, zero padding and a 1 at initialization.
The delimiter keeps inputs with different numbers of trailing zeros distinct.
Choose the padding so the total length is divisible by seven.

## One pass

Start with carry zero. Look up the new digit using the old digit and carry.
The new digit is also the next carry. At the end, append the four digits
from the column on the right, indexed by the final carry.

| Carry | Input 0 | 1 | 2 | 3 | Append |
| --- | ---: | ---: | ---: | ---: | --- |
| 0 | 0 | 3 | 2 | 1 | `0222` |
| 1 | 1 | 2 | 3 | 0 | `1322` |
| 2 or 3 | 3 | 2 | 1 | 0 | `3122` |

Every row is a permutation. Delete the four new digits and use the preceding
output digit to recover the old input. Iterating this inverse recovers the
whole initial word. The ending 1 forces the third append case on every
pass of the padded construction. Other layouts below can choose a different
case. All old digits undergo the scan even when their values stay the same.

## Where the extra digits come from

Let `u` be the infinite stream `02113220211322…`. The [diagonal
transducer](../arithmetic/README.md) on `u` produces the four indicated digits
followed by **exactly u**, for every incoming carry. Compare the first
eleven digits and verify that the carry after digit four agrees with the
carry after digit eleven. Since the input repeats every seven digits,
that local calculation proves the infinite identity. The next pass thus
has all the symbols it needs, including the same unused suffix.

The boundary is observable without choosing a longer display window. If
the original padded length is m, then after pass n+1 the last failure of
period seven on the diagonal is at index m+4n+1. Its digit is 1, and the
digit seven places later is 3. All later comparisons agree. The proof
also gives a precise sense in which the **used** digits keep changing.
For every positive period p and every bound N there is a pass t ≥ N and
an already allocated digit i ≥ N whose values at t and t+p differ. Each
individual digit i still has a period dividing 4^(i+1).

## Locate the information in space and time

* The two bits of digit i in pass n occur at physical sites n−i−1, n−i on
  tick n+i. The first bit is the high bit. Consecutive scans overlap in time.
* At tick n one can already decode all m+4n digits from the last 2(m+4n)
  cells ending at site n. The decoder applies a known local triangular
  computation to that window. This statement concerns encoded information.
  It does not imply that signals travel four digits per physical tick.
* For **nonoverlapping reads** take pass n at diagonal n+4^(m+4(n+1)).
  Use the next diagonal for the result. The result agrees digit for digit
  with the input at the next scheduled pass. The intervening Rule 30
  updates all happen. Changing either raw output site in a diagnostic copy
  changes the same moving site at the next read. These long waits simplify
  the proof and are unnecessary for the natural overlapping scans.
* At a fixed nonnegative site j and tick t ≥ j, set n = floor((t+j+1)/2).
  Use digit t−n of pass n, taking its low bit for even t+j and high bit
  otherwise. For t < j the site is blank. This accounts for every tick,
  including all ticks between the long reads.

## Initial row and whole-row return

Read left from zero. The untouched material is `00011001011110` repeating.
In the frame moving one site left per tick this row repeats after seven
ticks. Its two front cells emit `0211322`. To prescribe m digits, undo
one step per digit, last digit first. For a desired pair (a,b) and a bit y
of the target row, recover the preceding pair as (y XOR (a OR b),a).
Scan left. Fourteen steps synchronize the four possible starting pairs in
each phase. A patch of 14m cells suffices.

At pass 7n the new length m+28n is again divisible by seven. The new
word followed by the same periodic suffix determines every cell of the
row to the left of the moving origin, by the same inverse rule. All sites
to its right are blank. This proves equality of complete configurations.
No finite cutoff or time limit enters the proof.

## A gate that writes new blocks

Use these separate fixed rows. Choose a hexadecimal opcode g from the
[register](../register/README.md). Put the low 22 bits of the following constant
from site 0 leftwards. Put A at −4 and B at −5, replacing zeros. For
i ≤ −22, use bit (−i mod 14) of `0x2987`. Use zero for i > 0.

```text
0–3   1739200  1855626  1705160  1740360
4–7   1740034  1857354  1705152  1740352
8–B   1740040  1857348  1851850  1784520
C–F   1740036  1784904  1784456  1784448
```

For each n ≥ 0 read the complement of the answer at tick 11+5n, site
−10−3n, and the answer itself one tick later, one site farther left.
It is bit A+2B of g. The chosen block is `1322` for true and `3122`
for false. The second high bit in a block determines the next block for
**every** incoming carry. At any report, flip that one physical bit in a
copy. Every later report changes. The previous input diagonal is intact.

For NAND on 11 the first reads are 0 at (12,−11), 0 at (17,−14) and 0
at (22,−17). A flip just after the second read changes the third to 1
and the subsequent answers remain 1. On each ordinary run the left-moving
edge sends one bit indefinitely. The sixteen opcodes are selectable by
initialization. This example has no arbitrary instruction stream.

## Proof index

| Lean source | Main checks |
| --- | --- |
| [PeriodicCommands](../../../Rule30/PeriodicCommands.lean) | Fixed-phase carrier, finite synthesis, prefix and suffix |
| [GrowingWord](../../../Rule30/GrowingWord.lean) | `fresh`, `forever`, `boundary`, `readback` |
| [GrowingDiagonal](../../../Rule30/GrowingDiagonal.lean) | Period-14 encoder, `physical`, `frontier` |
| [GrowingRead](../../../Rule30/GrowingRead.lean) | `window`, `read_exact`, `recoded`, `faithful`, `detector`, `unbounded`, `handoff` |
| [DiagonalSweep](../../../Rule30/DiagonalSweep.lean) | `disjoint`, `link`, `one_flip`, `next_tape`, `future` |
| [GrowingSignal](../../../Rule30/GrowingSignal.lean) | `choose`, `forwards`, `relay`, `redirected` |
| [DiagonalGates](../../../Rule30/DiagonalGates.lean) | All 64 gate/input rows, `ready`, `outputs` |
| [DiagonalFeedback](../../../Rule30/DiagonalFeedback.lean) | `causal`, a single edit and every subsequent read |
