# Fresh digits on every return of a finite patch

Start with `1001` at sites −3 through 0 and zeros everywhere else.
Observe the line every four ticks, with ray j at site j+t on tick t.
The same four-cell patch comes back, shifted four sites east each
time. Three more cells give a binary down counter. They start blank
and need no further installation.

| Tick | Rays −7 to 0 | H M L | Value |
| ---: | :---: | :---: | ---: |
| 0 | 00001001 | 000 | 0 |
| 4 | 11011001 | 111 | 7 |
| 8 | 11001001 | 110 | 6 |
| 12 | 10011001 | 101 | 5 |
| 16 | 10001001 | 100 | 4 |
| 20 | 01011001 | 011 | 3 |
| 24 | 01001001 | 010 | 2 |
| 28 | 00011001 | 001 | 1 |
| 32 | 00001001 | 000 | 0 |

[The four-tick proof](../../../Rule30/GridRevisitPatchFour.lean)
allows independent raw inputs on rays −7, −6 and −4, with −5 low.
Cells farther west can contain anything. Each period gives

~~~text
L' = NOT L
M' = M XOR (NOT L)
H' = H XOR ((NOT M) AND (NOT L))
~~~

The rest of the row keeps evolving. At tick 32 the next digit on
ray −9 has just changed to one. The [replay](grid_revisit_patch.py)
checks 1,024 distinct words through tick 4,096 on rays −4, −6, −7,
−9, −12, −13, −15, −18, −19 and −22. Only the three low bits are
claimed to be a literal down counter.

~~~sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_patch --bits 10
python -m unittest discover -s tests/python/general -p test_grid_revisit_patch.py -v
lake build Rule30.GridRevisitPatchFour Rule30.GridRevisitPatchBoard
~~~

## What drives the rest of the digits

[The general theorem](../../../Rule30/GridRevisitPatch.lean) starts
from any finite nonzero patch occupying [L,R] with R high. Write
P for a period of the patch in moving coordinates. Twice the period
of two eastern inputs always restores their western neighbor, so
2^(R−L+1) is sufficient. The tiny example uses the shorter P = 4.

Compare the row at launch with its state after P·2^i ticks. The
difference has a rightmost ray dᵢ, because the patch returns while
its leftmost one moves two rays west per tick. That ray is below L
and strictly west of every previous d. Every digit is therefore on
a ray that started blank. Equality of the two eastern inputs keeps a
difference at dᵢ forever. The digit flips every P·2^i ticks and all
rays to its east reset on that interval.

At any multiple of P·2^i, erase just the returning original patch in
a diagnostic copy. Every bit east of dᵢ is now low, so dᵢ remains
fixed forever. In the unedited orbit it flips. [The drive proof](../../../Rule30/GridRevisitPatchDrive.lean)
also shows that at arbitrarily late times each digit sufficiently
far west supplies both a toggle and a hold to the next ray on two
ticks P·2^i apart.

## A fixed-time interface

For target dₙ the finite cells strictly between dₙ and L encode the
n lower digits. A codeword is obtained from the first 2^n launches.
Every lower word occurs once. Selecting the matching block for an
input may require computing that many launches in advance. On the
ordinary orbit the required blocks arise on their own.

The [block proof](../../../Rule30/GridRevisitPatchBlock.lean) allows
any initial target value and any continuation west of it. At time P
the block has changed to the next valid code and the target has
been toggled by a Boolean function of the n inputs. Its truth table
has odd parity. For any two lower addresses some setting of the
others reduces the toggle to AND up to input and output inversions.
The code can change several physical cells when one logical input
changes. The three-bit example above has literal independent pins.

[The two-pin program](../../../Rule30/GridRevisitPatchBoard.lean)
also returns. Each repetition executes the same program and release
gate, while unboundedly many fresh digits evolve farther west. The
period bound there is exponential in patch width. Changing the fresh
register cannot affect an eastern ray, so the repeated release
by itself cannot branch on the new western state. A universal
interpreter and a fixed physical halt criterion remain open.
