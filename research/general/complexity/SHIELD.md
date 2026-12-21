# Independent inputs after a live count test

The [ten- and thirty-state branching programs](../../../Rule30/ComplexityShieldScan.lean)
now have a second way to prepare the initial row. Every cell is zero,
one, or an unchanged copy of one input bit. Different vertices can
ask for different bits. A single Rule 30 cell gives the answer at
a time and place fixed before the inputs are chosen. Both exteriors
are zero. Any finite number of layers works.

There is a cost. The [original ten-state](DRIFT.md) and
[thirty-state](THIRTY.md) scans take linear time in the number of
layers, with a preparation that can combine bits. Here the time grows
**exponentially in the number of vertices visited**. The result
separates a wiring problem from a cost problem. The strongest general
lower bound for ordinary prediction here is still [NC¹](UNIFORM.md).

A [finite transmission bound](WINDOW.md) rules out polynomial
preparation by one specific method of repeatedly installing
count-preserving tests. It requires exact Q transmission across
the field on arbitrary suffixes and allows different fields at
different ages. A [second bound](WINDOW.md#sparse-counts-and-changed-outputs) covers
count-changing tests when both responses return every continuation.

## Why a later input can be difficult to write

Consider two instructions. The first reads x, the second reads y.
To have the second plate ready when the computation reaches it, the
compiler can work backwards through the first instruction. Even if
the program wants two separate input cells, one of the resulting
initial bits might be x XOR y. In the [ten-state audit](DRIFT.md)
some bits really do combine several inputs this way.

A clock period is a word of twelve symbols. Each symbol describes
the two cells just before the next part of the row. The well-behaved
signed instructions pass a clock through their entire width without
disturbing it. An active zero test changes this history during
backward preparation. Put a spacer between that test and the signed
instructions.

```text
                         One slot, in execution order

   counter and bit → count test → spacer → arithmetic with one input → next slot
                                      ↑
                   repeated copies of the same 14 cells

   During preparation the test can change the clock.
   After the spacer the arithmetic sees only whole clock periods.
```

## Why the spacer works

Use the tile `00010100011111`, in the order encountered by the
machine. In preparation order write a clock as R = `022102212002`.
Suppose the first r symbols already match R, where 0 ≤ r < 12.
The next symbol can be any of the three possibilities. One tile
forces the first r+1 symbols to match. A complete leading R passes
unchanged and leaves the same tile ready to handle the rest.
[Lean checks the 36 cases and the induction](../../../Rule30/ComplexityShield.lean).
Consequently 12k copies correct an arbitrary history of length 12k.

In forward execution, each four tiles add three pulses. The 12k
copies add 9k. A delay of 108k ticks consumes exactly those 9k
pulses and reveals the continuation. The [forward theorem](../../../Rule30/ComplexityShieldPlate.lean)
preserves the old count, however large, and the control bit, whether
high or low. No observer loads the next operand or edits the row.

The [factorization theorem](../../../Rule30/ComplexityShieldFrame.lean)
also applies to a sensor assembled from several stages and fixed
inverse histories. Its width must be fixed, and processing a history
of length j must produce a residual history of length j plus the
sensor duration. [Both sensors satisfy this](../../../Rule30/ComplexityShieldSensors.lean).
After correction the clock passes through the signed instructions,
so the remaining preparation is independent of their operands.
[Every initial cell](../../../Rule30/ComplexityShieldPorts.lean)
is then either fixed or an uncomplemented input. This includes
clipping the row to the output cell's dependency cone.

## Exact cost

Let j be the elapsed number of twelve-tick periods at the start
of a slot. The sensor takes d periods and the signed block contains
m operations, each taking 303 periods. The spacer uses k = d+j.
The next slot starts at 10(d+j)+303m periods. Starting with j = 0,
[the induction](../../../Rule30/ComplexityShieldMachine.lean) gives

```text
A = 10d + 303m
j after s slots = A (10^s − 1) / 9
output tick = 12j + 13
```

| Program | d | m | A | Slots for L layers |
| --- | ---: | ---: | ---: | ---: |
| Ten states | 48 | 55 | 17,145 | 10L |
| Thirty states | 2,521 | 1,897 | 600,001 | 30L |

Two separate issues remain for a logspace reduction. Can a growing
number of states be tested with polynomial cost? Can the repeated
input preparation also have polynomial cost? Even a positive answer
to the first question would leave the present spacer too expensive.

## Small physical replay

The [replay](shield.py) uses a smaller sensor. A zero count loads the
input bit. A positive count decrements. Both paths clear the flag.
Start at zero and read whether the final count is zero. A diagnostic
trace reads the count and zero flag inside each slot. These samples
have no role in the execution.

| Input length | Sites carrying bits | Read tick | Read site | Answers in binary input order |
| --- | --- | ---: | ---: | --- |
| 2 | −8,061 and −135,173 | 90,169 | −49,337 | 1011 |
| 3 | Above and −1,409,725 | 909,769 | −504,289 | 10111010 |

The AVX-512 replay checked every assignment on patches of 139,507
and 1,414,059 cells respectively. Comparing the entire starting
patches confirmed those were the only sites that changed. These
small runs test the spacer and its wiring. The arbitrary-length
ten- and thirty-state results use the Lean proofs.

```sh
make orbit_fast preload_fast
python3 -m research.general.complexity.shield
python3 -m research.general.complexity.shield --slots 3
python3 -m unittest tests.python.general.test_complexity_shield
lake build Rule30.ComplexityShieldScan
```
