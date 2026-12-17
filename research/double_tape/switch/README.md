# One counter controls a write on the other

[Rule30/DoubleTapeSwitch.lean](../../../Rule30/DoubleTapeSwitch.lean) proves that
a zero in B complements the stored parity bit of C. The other raw taps
of C retain their ordinary phase at the write. All measurements come
from one unmodified Rule 30 orbit.

Use the [three-region row](../overview/README.md#two-independently-initialized-decrements)
with `P = S = 0`. Fix any positive width n, choose `C < 2^n`, and
load any B independently. At checkpoint i before or at B's first zero,
the binary register encodes

```
C_i = (C − i) mod 2^n.
```

Theorem `counter.start` gives the initial value and `counter.next`
proves an ordinary decrement with rollover from zero to `2^n − 1`.
Theorem `rolling` proves that the physical register follows this
recurrence even if it rolls over many times before B reaches zero.
The lower geometric C marker has its own first zero. Its later
interpretation is unnecessary for the binary recurrence.

## The actual read and write

Write `t = 2020i` and `j = o + t`, where `o = 233 + 202w` is the
upper command origin. These are literal site values.

| Tick | Site | Value |
|---|---|---|
| `t` | `j − 5` | `C_i mod 2` |
| `t + 1871` | `j + 1870` | `[i = B]` |
| `t + 1873` | `j + 1868` | `(C_i mod 2) XOR [i = B]` |

The first and last sites lie on the same moving ray. At the intermediate
tick +1872, Rule 30 has put the complement of the saved bit, a zero,
and the positive test for B into the three inputs for the final write.
The gate does not depend on the external decoder for C.

For each of C's other taps, theorem `switch` compares the output at
+1873 with the corresponding tap of the reference stream at exactly
the same phase. Every one agrees. This follows from agreement at
+1870 through the command and a three-tick light cone. The input C,
the location of each tap, and the reference do not depend on B.

The result concerns a change in the **raw** low tap. The other taps
form a permuted encoding. Their agreement does not imply that every
higher bit in a conventional binary numeral is preserved. The proof
ends at the B-controlled write. Automatic re-entry into another
countdown with the changed word remains open.

## Replay

```sh
lake build Rule30.DoubleTapeSwitch
python3 -B -m unittest discover -s tests -p 'test_double_tape*.py' -v
python3 -m research double_tape_switch 0 5 2 2
```

With B initially 5 and C initially 2 at width 2, the measured C values
are `2, 1, 0, 3, 2, 1`. At the final write the ordinary two-tap word
would be `(1, 0)`. The live zero produces `(0, 0)`. The replay evolves
a separate reference solely to check the unaffected taps.
