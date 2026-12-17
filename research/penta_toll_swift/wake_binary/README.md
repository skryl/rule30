# Two-bit addition with a recurring carry

Add `2A + D` to `2B + E`. The [twelve input sites](../../../Rule30/PentaTollSwiftWakeBinary.lean)
from 0 through 11 contain `1 ¬A A B ¬A 1 1 ¬D ¬E 0 ¬E 1`. Both tails
are blank. The [four outputs](../../../Rule30/PentaTollSwiftWakeBinaryGate.lean)
repeat in a moving register. For any integer `n ≥ 0` let `s = 256n`.

| Value | Tick | Physical site |
| --- | --- | --- |
| Low carry | s + 1 | s + 7 |
| Low sum | s + 1 | s + 8 |
| Overflow | s + 5 | s + 3 |
| High sum | s + 6 | s + 9 |

A [diagnostic reversal](../../../Rule30/PentaTollSwiftWakeBinaryCausal.lean)
of the low carry changes the high sum on every subsequent return. It
changes overflow exactly when A and B differ. With unequal high bits,
the [effect reaches arbitrarily high digits](../../../Rule30/PentaTollSwiftWakeBinarySpread.lean).

The [overflow test](../../../Rule30/PentaTollSwiftWakeBinaryAlarm.lean)
reads two simultaneous highs at `x` and `x + 13`. At tick `t` take
`x = t − 1`, shifted one further site west when `t mod 256 = 5`.
A match occurs exactly at that phase on overflowing inputs. This is a
moving arithmetic test. An arbitrary-width repeatedly writable counter
and a fixed halt alarm are still needed.

```sh
lake build Rule30.PentaTollSwiftWakeBinarySpread
```
