# A five-way read with one copy of every operand

Install a natural number N and five natural numbers M₀,…,M₄ on the
[original five-rule queue](../../forward_loom_bobbin/fifo/README.md).
After two installation sweeps and twelve further sweeps, the first
high of the new binary tape executes command

    M[N mod 5] mod 5.

[Quotient.literal](../../../Rule30/BobbinLogicQuotientSource.lean)
locates this high after at most three leading zeros and proves that
the selected appendant is written. Each of the six inputs occurs
in one run of identical thirty-bit blocks. The installer computes
neither remainder. The queue performs the read without edits or
outside instructions.

For example, set N = 7 and M = (6, 0, 9, 5, 3). At command 171,304,
counting from zero, the generated high chooses 00110. The address
picked the third register, whose value nine gives command four.
In a separate diagnostic, clearing one generated high of that
register changes the command to three and the appendant to 0.

This gives one data-dependent command. The register holding the
quotient regenerates its own representation under fixed entering
phases. The finite timing words are consumed. There is no theorem
that the read controller sustains itself indefinitely, nor a
physical Rule 30 alarm.

## Division and the next program

Work with the FIFO of absolute high positions modulo five. Let A be

    11011 22122 33233 44344 00400

Write Aⁿ for n copies in a row. The first nine entering phases
442444440 convert each initial high at residue four into 220223.
One final sweep enters at zero. Each 220223 writes five highs and
advances the cursor by one. In groups of five the outputs concatenate
to exactly A. The single-copy outputs for the five possible entering
cursors are precisely the five displayed blocks in order.

[The recurring route](../../../Rule30/BobbinLogicQuotient.lean)
uses phases 41100112 to convert each A into 112322. The ninth sweep
enters at four. Again the five successive outputs spell exactly A.

| Input | Sweeps | Full output groups | Extra highs | Exit cursor |
|---|---:|---|---|---|
| n fours | 10 | A repeated ⌊n/5⌋ times | First 5(n mod 5) highs of A | n mod 5 |
| Aⁿ | 9 | A repeated ⌊n/5⌋ times | First 5(n mod 5) highs of A | (4+n) mod 5 |

A group of five copies preserves every entering phase, so exact
divisions compose. For any k ≥ 0, install N = 5ᵏn. After k exact
divisions the last division acts on n. The [general transfer](../../../Rule30/BobbinLogicQuotientRun.lean)
takes 9k+10 sweeps after installation. At the final sweep it executes
an arbitrary additional FIFO word starting at the exit cursor q of
the last division. Its generated output follows the quotient and
the extra highs. A second arbitrary word can precede them.
[Quotient.checkpoint and resume](../../../Rule30/BobbinLogicQuotientStages.lean)
allow the intermediate register to be replaced on unchanged timing
words. For k = 0 no divisibility condition is needed.

## The read

Use a single four as the output prefix. For the additional FIFO word,
use five banks of ones, each followed by one three. Add a fixed number
of ones to each bank during installation.

| Exact divisions before the last | Physical register order | Extra ones in that order |
|---|---|---|
| k = 0 | 1, 0, 4, 3, 2 | 1, 4, 4, 3, 1 |
| k > 0 | 2, 1, 0, 4, 3 | 1, 4, 4, 2, 2 |

1. The final division leaves cursor q immediately before the banks.
   Physical bank j now emits repeated copies of q+2+j modulo five.
   The interleaved threes advance the cursor. The fifth restores q.
2. On the next sweep the prefix four writes q+2 and q+3 at the
   front. Every complete A contains five threes, so it has no net
   effect on the cursor. The short remainder shifts it by four
   only for n mod 5 = 3. Exactly one generated bank consists of
   threes. It vanishes while adding its length to the cursor. The
   remaining four generate descendants without moving the cursor.
3. The [two-high prefix](../../../Rule30/BobbinLogicQuotientRead.lean)
   now receives the selected count through that cursor. Its first
   child lands one, three, two, zero or two positions beyond the
   starting cursor, for q from zero through four respectively.
   The extra ones cancel this offset, q and the remainder shift.
   The first high in the new tape therefore executes command
   M[n mod 5] mod 5.

[Quotient.generate and actOn](../../../Rule30/BobbinLogicQuotientArray.lean)
show the generated operands immediately before these three sweeps.
[Quotient.diagnostic](../../../Rule30/BobbinLogicQuotientEdit.lean)
clears a single generated high of any nonempty register after the
first of the three. The resulting phase changes exactly for the
selected register. Its high is a three exactly in that case.

## Cost and replay

At k = 0 the [binary installation](../../../Rule30/BobbinLogicQuotientCost.lean)
has 56,146 + 30(N + ΣMᵢ) bits in the replay. The proof gives the exact
coefficient 30 for every k and an upper bound of

    30(225⌊(9k+11)/2⌋³ + 193 + N + ΣMᵢ) + 16

bits, including all [Drift](../../forward_loom_bobbin/drift/README.md)
timing words. Sweep lengths vary. The [replay](bobbin_logic_quotient.py)
uses the ordinary binary appendants, then checks the final command
one bit at a time. Tests also exercise the last two sweeps on all
5⁵ tables of residue values at all five addresses.

```sh
python -m research.bobbin.logic_quotient.bobbin_logic_quotient 7 6 0 9 5 3
python -m research.bobbin.logic_quotient.bobbin_logic_quotient 7 6 0 9 5 3 --erase 2
python -m research.bobbin.logic_quotient.bobbin_logic_quotient 175 6 0 9 5 3 --k 2
python -m unittest tests.python.bobbin.test_bobbin_logic_quotient
lake build Rule30.BobbinLogicQuotientEdit
```
