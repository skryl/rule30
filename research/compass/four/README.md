# Every reversible operation in one four-bit layout

Set **four independent physical bits** at sites 5, 4, 1 and 0.
Use the names D, B, A and C in that order. At tick 512 read sites
517, 516, 513 and 512. A 48-cell program selects any of **32,768
different operations**. The program and both spacers return in full,
translated by 512 sites. Every later round uses the last answer as
its input, without a reset or an external write.

These are *all* the operations that could be observed on these four
moving rays after any fixed time, even with an infinite common
background. All four outputs use the original input values in

    D' = D XOR f()
    B' = B XOR g(D)
    A' = A XOR h(D,B)
    C' = C XOR k(D,B,A)

Each function is arbitrary. Their truth tables have 1 + 2 + 4 + 8 = 15
bits in total. Read D, then B, A and C to invert the operation.
This dependency order rules out, for example, swapping D and C.

## An example that uses every state

Choose the hexadecimal key `4111`. It toggles D unconditionally,
B when D is zero, A when D is one and B is zero, and C when
D and A are zero and B is one. Let X = D + 2A and L = B + 2C.
The low bit of L decides whether X subtracts or adds one when
X is odd. At X = 0, L increments modulo four. At X = 2, only
its low bit toggles. Odd X leaves L alone. X wraps modulo four.

| Tick | DBAC | X | L |
| ---: | ---: | ---: | ---: |
| 0 | 1000 | 1 | 0 |
| 512 | 0010 | 2 | 0 |
| 1,024 | 1110 | 3 | 1 |
| 1,536 | 0110 | 2 | 1 |
| 2,048 | 1010 | 3 | 0 |
| 2,560 | 0000 | 0 | 0 |
| 3,072 | 1100 | 1 | 1 |
| 3,584 | 0100 | 0 | 1 |
| 4,096 | 1001 | 1 | 2 |

The next eight transitions repeat these X and B values with C
complemented. At tick 8,192 the entire four-bit layout has returned.
Squaring an operation fixes D, squaring it again fixes B as well,
and two more squarings restore every bit. Thus sixteen rounds
always suffice. This bound concerns the register and the region
to its right. Cells farther left continue to evolve.

## Building a seed

A key is a number from 0 through 32,767. Read its bits from bit
zero upward. Bit 14 is f(). For an input D let s = 7D. Read g at
bit s, h at bit s + 1 + B, and k at bit s + 3 + B + 2A.
The Python function `compile_table` accepts the sixteen integer
outputs in binary DBAC input order and checks the dependency
condition. It rejects any other table.

From site zero upward place C, A, 1, 0, B, D, then the 48 program
bits. Site 6 + i is bit number `key` of column i of the
[dictionary](../../../Rule30/CompassFourTable.lean), numbering from zero.
For key `4111` the 48 bits are `41048c710cea`, least significant
bit first. Fill both exteriors with zeros. Any replacement of the
left exterior leaves all four moving outputs unchanged.

In coordinates relative to the advancing origin, site i at tick t
means physical site i + t. One update toggles site i by the OR
of sites i + 1 and i + 2. If two rows agree strictly to the right
of i, that agreement persists and their XOR at i remains unchanged.
Consequently every observed output is its input XOR a function of
only the earlier inputs. The 512-tick construction reaches this
upper bound with one common layout.

## Checks

```sh
make orbit_fast
python3 -m research compass_four 4111 1000
python3 -m research compass_four --check
python3 -m unittest discover -s tests -p test_compass_four.py
lake build Rule30.CompassFourPeriod
```

The replay uses the ordinary orbit runner. The exhaustive Python
check keeps a separate integer per site and runs all keys in parallel.
The [original C++ check](../../../wip/sections/checkallfour.cpp) uses sixteen
separate input words per program from the saved search output.

All Lean names below are in `Rule30.Rotor.Front.Pair.Compass.Four`.

| Source | Result |
| --- | --- |
| [CompassPlane](../../../Rule30/CompassPlane.lean) | `stripe.correct` selects the requested key bit in every lane. |
| [CompassFourCheck](../../../Rule30/CompassFourCheck.lean) | `verified` checks the entire 512-tick table on all 524,288 program and input pairs in the Lean kernel. |
| [CompassFour](../../../Rule30/CompassFour.lean) | `Holds.after` relates the packed calculation to the infinite row. `Ready.forever` proves recurrence for every round, including restoration of all nonnegative rays outside the data. |
| [CompassFourProgram](../../../Rule30/CompassFourProgram.lean) | `Program.correct`, `Program.invert`, `distinct` and `Program.execute` prove compilation, inversion, uniqueness and execution. |
| [CompassFourComplete](../../../Rule30/CompassFourComplete.lean) | `complete` and `repeatable` cover all observations at these rays with a common exterior. `program_distinct` separates the physical programs. |
| [CompassFourPeriod](../../../Rule30/CompassFourPeriod.lean) | `Program.thenDo_apply` gives composition. `period` and `Ready.returned` bound the return time. |

The machine can use a stored result to choose another update
indefinitely. A decision made by these same four rays can never
see information that exists only to their left. Unbounded feedback
requires a different read mechanism.
