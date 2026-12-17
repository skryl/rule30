# A reusable XOR comparison at a fixed station

A finite list of comparisons runs on a single Rule 30 row. Each
entry supplies two independent bits a and b and a duration of at
least four units. One unit is 100 ordinary ticks. The detector
watches **01 at sites 0 and 1 on every tick**. It first fires
one tick after the start of the last unit of the first unequal
entry. For equal operands throughout, even an empty list, it
never fires.

The list is loaded before launch. A miss resets the register
and restores the entire remaining program. The next operands
are fresh inputs in the initial patch.

## A displaced inversion

Use the [NAND accumulator](../../watch/store/README.md) on its 155-cell
left period and blank right tail. The initial word at site 2
is 82 in low-bit-first order. For an entry of d units, run
the following commands.

1. Make 25d−76 silent four-tick passes. Add one more if b is zero.
2. Run NAND with zero to put one into the accumulator.
3. Run NAND with the complement of a. This writes a.
4. Make one more four-tick pass if b is one.
5. Test the result. A miss occupies one unit and restores zero.

One four-tick pass inverts the register. Moving that pass from
before the reset to after the second NAND changes the polarity
of a while preserving the test tick. The first operand controls
one NAND input. The second controls the position of that pass.
No equality test occurs in the compiler.

Take T = 100(D+d−1), where D is the sum of all earlier durations.
After a quiet prefix, the raw cells of the original orbit give

| Tick | Site or sites | Value |
| --- | --- | --- |
| T−4b−100 | −5 and 2 | NOT a and 1 |
| T−4b | −1 and 2 | b and a |
| T | 2 | a XOR b |
| T+1 | 0 and 1 | 01 exactly on a mismatch |

All ticks during the waiting passes and writes are covered by
the silence theorem. An unbounded number of earlier matches
changes none of these guarantees.

## Replay and proofs

```sh
python3 -m research compass_bell_aperture_xor 11,6 11,4 00,9 10,8 --full
python3 -m unittest discover -s tests -p test_compass_bell_aperture_xor.py
lake build Rule30.CompassBellApertureXor
```

In this example the input pairs appear at ticks 496, 896, 1800
and 2600. The writes at ticks 500, 900 and 1800 give zero.
The first 01 occurs at tick 2601. The default replay compiles
just the initial cells inside the light cone. The full option
builds the whole finite patch. Both use ordinary Rule 30 on
every tick.

Names are under
`Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Xor`.
[Gate](../../../Rule30/CompassBellApertureXorGate.lean) proves `together`,
`evaluated`, `pass` and `fire` on an arbitrary locked input and
any remaining program. [Xor](../../../Rule30/CompassBellApertureXor.lean)
proves `installed` for an ordinary fixed-tail encoding. Theorems
`operands`, `output`, `resume`, `first`, `silent` and `correct`
cover the complete series of comparisons.
