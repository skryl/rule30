# A four-site Canal sender rejects exactly 0001

[Gate](../../../Rule30/CanalWedgeGate.lean) · [Signal](../../../Rule30/CanalWedgeSignal.lean) · [Certificate](../../../Rule30/CanalWedgeTable.lean)

Place the phase-4 Canal wall through site d and place `0x8c2adb47`
least significant bit first in the next 32 cells. At sites d+33
through d+36 read a, b, c, e in order from west to east. Everything
farther east is free. The sender tests

```
a OR b OR c OR (NOT e)
```

| Four raw cells | Outcome |
| --- | --- |
| 0001 | A permanent lock by tick 55. No report at any tick. |
| Any other word | The first 01 and a full 0xADB packet at tick 85. |

At station d−41n the packet arrives at tick 85+129n. The local
period-13 heartbeat first fails one tick later. The lock on the
negative branch protects every downstream station forever.

Every word at Hamming distance at most two from `0110` transmits.
In particular clearing the whole mark to `0000` still transmits.
This is useful only with a known quiet code. An error on the quiet
word could also send a packet. The gate does not authenticate
arbitrary traffic or turn four moving taps into adjacent sites.

The certificate follows all fifteen transmitting words together.
At every step it checks both choices for the next unknown eastern
cell. The lock certificate checks the remaining input in the same
way. Python regenerates the finite tables. Lean checks them in the
kernel and proves the infinite statements.

```sh
lake build Rule30.CanalWedgeSignal
python3 -m research canal_wedge
python3 -m unittest discover -s tests -p test_canal_wedge.py
```
