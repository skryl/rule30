# A growing record alongside a lossless two-bit controller

Use [Toggle](../toggle/README.md) with zero delays. Fix the two input bits
and any finite length N. For every k ≤ N there are k specified sites
on the row after k rounds whose samples distinguish **all** 2ᵏ
possible histories of the first k generated command bits. The sites
work simultaneously for every choice of the remaining instructions.
They form a triangular code. Decoding bit i requires only sample i
and the decoded prefix.

The instructions encode the intended answers before the run. These
sites retain information from the initial row. We have an external
inverse and a genuine two-bit feedback path. We do **not** yet have
a feedback path from this growing record.

## The circuit and its coordinates

The register starts with a,b at sites 12 and 11. To request answer hᵢ,
use a copy or complement of the first operand. The installed polarity
is a XOR h₀ on the first pass, then (NOT hᵢ₋₁) XOR hᵢ. After a gate
answers c, its returned operands are NOT c and b XOR c, where b is
the current second operand. Either gate preserves both inputs.
[The generated command](../../../Rule30/MarchLogTape.lean) is a literal
physical bit in this ordinary orbit. There are no interventions.

| Event | Tick | Site |
| --- | --- | --- |
| Start round i | 52 + 748i | origin −26 − 343i |
| Generated header | 670 + 748i | −305 − 343i |
| Archive sample i | any t | t − 118 − 1091i |

At round k the newest past sample lies 1,051 cells to the right of
the register origin. Each earlier one lies another 1,091 places east.
The [finite installation](../../../Rule30/MarchToggleFinite.lean) has a common
period-143 west and a blank east for every program length.

## Why a single row suffices

Suppose the first unequal answer is i. The first unequal polarity
is also i. At the input of its gate the high bit of the second
instruction differs. Every shared [March command](../../../Rule30/MarchLogCut.lean)
adds 39 cells to the depth of the first difference. A whole shared
[Toggle pass](../../../Rule30/MarchLogCarry.lean) adds 1,091, including both
diagonal scans. Counting the two startup commands and the shared
first instruction gives the [rightmost initial difference](../../../Rule30/MarchLogStore.lean)
at −118 − 1091i. Left permutivity carries it one step east per tick.
All earlier samples remain equal and sample i differs.

The [inverse and archive theorem](../../../Rule30/MarchLogResult.lean) prove
the converse for equal prefixes too. At step i predict the sample
using a reference program with the known prefix and a zero suffix.
A mismatch means the real answer was one. This inverse runs extra
comparisons outside the automaton. It gives no inexpensive local
halt test.

## Replay

Starting from 00, histories 000 and 110 both leave the register at
10. At tick 2296 the three samples at sites 2178, 1087 and −4 are
101 and 001 respectively. All eight length-three cases are in
[the tests](../../../tests/python/march/test_march_log.py). The [replay](march_log.py)
uses the necessary cone by default. Use `full=True` for the full
finite patch and fixed exterior.

```sh
python3 -m unittest discover -s tests -p 'test_march_log.py'
```
