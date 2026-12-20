# Rewriting one number after reading its low digit

The five-appendant binary source now has one program that can **expand
or shrink the same stored number**, selected by its low digit. The
next call reads the rewritten number. It needs a controller for each
call. An indefinitely returning controller and a universal encoding
remain open.

Store N copies of the high-residue word U = `230022` before a program,
with write cursor 3. For low digits 1 or 2 the program implements

```text
5x + 1  →  (2^a₁ · 3^b₁ · 5^c₁)x + d₁
5x + 2  →  (2^a₂ · 3^b₂ · 5^c₂)x + d₂
```

All eight nonnegative parameters are independent. Each arm may also
supply its own next program. The input determines which arm runs.
There is no specified meaning for other low digits.

## A three-call example

Set the first branch to 6x + 1 and the second to 3x + 2. The program
is identical for every starting N. Here a value written by call two
changes the operation in call three.

| Sweep | N before | Low digit | Quotient x | Operation | N after |
| ---: | ---: | ---: | ---: | --- | ---: |
| 138 | 26 | 1 | 5 | 6x + 1 | 31 |
| 276 | 31 | 1 | 6 | 6x + 1 | 37 |
| 414 | 37 | 2 | 7 | 3x + 2 | 23 |

At the end the source has 23 copies of U, the final marker `404`
and cursor 3. The resulting low digit 3 is outside the supported
domain. This endpoint is a finite check and carries no halt meaning.

[Lean proves the example](../../../Rule30/BobbinLogicTailFactorTrace.lean)
and every finite composition whose tested residues are supported.
An independent [binary replay](bobbin_logic_return_tail_factor.py)
used a compressed representation of 6,077,464,252,228 initial bits.
It processed 118,052,448,764,665 ordinary binary source commands,
checking the final high residues and cursor. The arithmetic trace
in the report is the expected sequence. Only the final value is
compared with the binary replay. The prepared depth is fixed at
installation and there are no edits during execution.

## How the quotient is reweighted

The [base-five pop](PressureShort.md) consumes the low digit and sends
each group of five U to an intermediate row. The two intermediate
rows are `01122` and `0101101201`. Two new routes reduce these rows to
the same high `2` in 17 and 19 sweeps. An arbitrary population therefore
becomes exactly x copies of that high.

A 23-sweep history sends a single 2 to two copies. A 39-sweep history
sends it to three copies. Each preserves the entering cursor on every
sweep. Every copy sees the same history, so these routes and the
earlier 37-sweep factor of five compose multiplicatively. Idle sweeps
at phase 1 synchronize the arms. The final 21 sweeps convert each 2
back to U. A common six-sweep selector lets the program put the right
number of additional U blocks and the next control word at the tail.
The chosen cursor histories arise from the source program itself.

* [Factor.pop](../../../Rule30/BobbinLogicTailFactor.lean) proves
  the multiplicative part on the population.
* [Factor.binary](../../../Rule30/BobbinLogicTailFactorCall.lean)
  closes the cursor loop and proves an instruction on the original
  source. The controller supplied to the next call is an argument
  to the compiler.

## Why division by two or three cannot simply reverse the clocks

For any nonempty word V, suppose a fixed transparent history s
maps a copies of V to b copies of V. Transparent means that each
exit phase equals its corresponding entry phase. A ratio b/a in
lowest terms can have **only powers of five in its denominator**.

The key is that 5 raised to the length of s copies are always
transparent, even if a single copy would change the phase history.
Compare two groupings of the same input. Taking 5^|s| repetitions
of the a-copy operation yields 5^|s| · b · |V| output highs.
Grouping them instead into a transparent packets of size 5^|s|
shows that a divides this length.

Repeat the transformation k times on a^k copies. A prime dividing a
but dividing neither b nor five must have its kth power dividing |V|.
Arbitrarily large k rules this out. The [Lean proof](../../../Rule30/BobbinLogicTailDenominator.lean)
works for every fixed duration and every nonempty V. In particular
two and three are available as multipliers but cannot be divisors
in this exact same-unit construction. Changing encodings during
the operation or mixing separate populations would require another
argument. This is a restriction on one source architecture. It
does not bound Rule 30 in general.

```sh
lake build Rule30.BobbinLogicTailFactorTrace Rule30.BobbinLogicTailDenominator
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_factor
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_factor
```
