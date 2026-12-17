# A physical result feeds a second Rule 110 gate

Write R for the elementary Rule 110 truth table. On one ordinary
Rule 30 orbit with five Boolean inputs, we get

    tick 11, site −1     F = R(A,B,C)
    tick 77, site −25    F again, inside a complete fresh gate
    tick 88, site −32    R(F,U,V)

Both U and V are independently chosen at installation. Their encoding
is independent of A, B, C and F. Neither an external reader nor an edit
supplies the second gate. With U = V = 1, the second result is the
complement of F.

In a separate diagnostic, flip just site −1 at tick 11. The later gate
gets the opposite bit on **every** input, and keeps the same U, V and
program. As a result the final output changes exactly when U = V = 1.
[Lean](../../../Rule30/MovingReelFeedback.lean) proves this for arbitrary
exteriors, including any values beyond the installed strip.

## Installation

Read each row of the table in increasing site order, low bit first.
The independent bit S controls the next shift. For blank exteriors use
`Rule30.MovingReel.start`.

| Initial sites | Bits | Value |
| --- | ---: | --- |
| −132 through −103 | 30 | Tag for U,V plus S |
| −102 through −25 | 78 | `0x149f50f299cc1ca22914` |
| −24 through −1 | 24 | 7234848 |
| 0 through 6 | 7 | C 0 0 B 0 0 A |
| 7 through 51 | 45 | `0x1f1925df179d` |

| U,V | Tag |
| --- | --- |
| 00 | `0x75a4fae` |
| 01 | `0x6839fca` |
| 10 | `0xe668490` |
| 11 | `0xf5a15e0` |

At tick 77, sites −55 through −32 hold 7234849 XOR S and sites
−31 through −25 hold V 0 0 U 0 0 F. At tick 92, the shifted packet
at −40 through −34 is S 0 0 V 0 0 U.

[The bridge](../../../Rule30/MovingReelBridge.lean) checks the landing word by
evolving both values of the next free cell and both diagnostic choices.
[The gate](../../../Rule30/MovingReelGate.lean) works from this 31-cell landing
word with unrestricted surrounding data.

This gives a second nonlinear gate using a computed operand. The two
other operands of this gate are still installed. The construction does
not yet feed a triple of neighboring first-layer results into a second
Rule 110 sweep, or give a repeatable simulation of Rule 110.

```sh
lake build Rule30.MovingReelFeedback
python3 -m research moving_reel
python3 -m unittest discover -s tests -p test_moving_reel.py
```
