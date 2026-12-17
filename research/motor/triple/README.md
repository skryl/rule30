# A computed target survives another reset

Three independent bits A, B and C feed the [22-tick controller](../loop/README.md).
Every input completes three resets. A raw bit written on the first
return controls a reversible three-bit calculation at the second.
One tick later the result flips C exactly when both control bits
were zero. That result can still affect the fourth reset.

## Read the cells

Use the moving reader at site 19, with the same fixed head, frame and
periodic backgrounds as before. The payload, low bit first, is

```text
0x4ba2da2a24 + A + 2B + 2^28 C + 2^84 u
```

The suffix u is any natural number. Each input changes just one
cell. There are no later inputs.

| Tick | Physical sites | What they hold |
|---:|---|---|
| 0 | 111, 112, 139 | A, B, C |
| 11 | 109 | NAND(A, B) |
| 22 | 113, 115, 135 | W = A AND NOT B, A, C |
| 44 | 116, 126, 128 | A, C XOR W, NOT B |
| 45 | 127 | C XOR [A = B = 0] |
| 66 | 25–116 | Complete controller, ready again |
| 88 | 27–118 | Controller restored exactly when A OR NOT B |

At tick 44, the three marked cells recover all three inputs. Invert
the last control to obtain B, then apply the same controlled XOR to
the target. The full growing word is independently recoverable too.

Here is how the zero test works. At tick 44 the cells at 126, 127
and 128 are respectively C XOR W, NOR(B,C) and NOT B. Their last
two values have OR equal to NOT B. The ordinary next tick gives

```text
(C XOR (A AND NOT B)) XOR NOT B = C XOR (NOT A AND NOT B).
```

At ticks 22, 44 and 66 the whole infinite row is back in the initial
format with the controller shifted by 2, 4 and 6 cells. Each return
adds 20 sites to the occupied word.

## Is the result used?

The table describes uninterrupted evolution. Two **separate
diagnostic runs** isolate particular cells.

1. Flip only site 113 just after tick 22. The second reset still
   succeeds. The target at 126 is reversed in all eight input cases.
2. Start again with A, B, C equal to 0, 1, 1. Flip only site 127
   just after tick 45. Both runs reset at tick 66. Only the changed
   run resets at tick 88. The original suffix can be arbitrary.

For the second test the proof finds an auxiliary word at tick 44
differing in four cells. After one step its whole row agrees with
the one-cell experiment at tick 45. This is a way to verify the
edited orbit using the same return theorem. The simulator performs
the single edit at tick 45 directly.

## Check the result

```sh
lake build Rule30.MotorTripleEdit
make orbit_fast
python3 -m research motor_triple --diagnostics
python3 -m unittest discover -s tests -p test_motor_triple.py
```

The [table proof](../../../Rule30/MotorTripleTable.lean) reduces the necessary
prefix lengths from 84 to 60, 36 and 12 cells. The [orbit proof](../../../Rule30/MotorTriple.lean)
identifies the literal operands, target, zero test and full resets.
The [one-cell proof](../../../Rule30/MotorTripleEdit.lean) verifies the delayed
effect on the fourth attempt.

This computes one controlled operation and reuses its result. The
later word still needs a representation in which the same procedure
can process arbitrarily many fresh operands and older records.
No fourth-reset outcome is a halting claim.
