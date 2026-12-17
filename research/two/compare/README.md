# A two-counter equality machine with an exact stationary halt signal

[TwoCompareInput](../../../Rule30/TwoCompareInput.lean) verifies an ordinary
six-label program under [TwoMachine](../../../Rule30/TwoMachine.lean). The input
is a pair of arbitrary natural numbers X and Y and a free 16-bit table.
One binary word gives a finite patch between fixed backgrounds. At tick
zero the machine is already executing its first instruction.

| PC | Instruction | Nonzero or unconditional exit | Zero exit |
| --- | --- | --- | --- |
| x | test X and decrement if positive | y | check |
| y | test Y and decrement if positive | x | growY |
| check | test Y and decrement if positive | growX | stop |
| growX | increment X | growX | |
| growY | increment Y | growY | |
| stop | halt | | |

At an X test, the current value of site 0 is high exactly for zero.
One tick later the same site tests Y on both branches. Each new
instruction begins at the complete encoding of the new configuration.
The two possible increment loops keep the other register constant and
increase the selected register without bound.

The [detector](../../../Rule30/DoubleDetector.lean) reads the eleven cells at
sites 0 through 10. Its word `11100101000` appears exactly once at
tick `7 + 2048 X` if X = Y. If X and Y differ it never appears.
There is no time gate on this detector. Silence between instructions
is part of the proof.

```
python -m research two_compare 1 1 --ticks 3000
python -m research two_compare 1 2 --ticks 4300
lake build Rule30.TwoCompareInput
```

The first example stops at tick 2055. At that same tick the second
example enters growX with both registers zero and starts incrementing.
The [replay](two_compare.py) predicts the next PC and time from the
current PC and a single site. It checks that result against an
independent instruction interpreter. [Tests](../../../tests/python/two/test_two_compare.py)
also compare whole successor rows including both tails.

## How the correspondence works

Use the [signed controller](../../double/counter/README.md) with phase 2, B = 30i,
C = 16j. A block of 32 commands subtracts one from both coordinates
i and j. Represent the six labels using these coordinates and a
tick offset from a signed command.

| PC | i | j | offset |
| --- | ---: | ---: | ---: |
| x | X | Y | −7 |
| y | X+1 | Y | −6 |
| check | 0 | Y | −6 |
| growX | −X | Y+1−X | 0 |
| growY | X+1−Y | −Y | 0 |
| stop | 0 | 0 | 0 |

The check instruction requires X = 0. Stop requires X = Y = 0.
The two increment encodings keep a nonzero signed difference, so
the joint alarm stays silent. [TwoCompareClock](../../../Rule30/TwoCompareClock.lean)
checks the raw samples even when the first zero lies thousands of
commands ahead. [TwoCompare](../../../Rule30/TwoCompare.lean) proves the exact
return, instruction timing, both unbounded exits and the
`Two.Realizes` simulation. [EncodingAdvance](../../../Rule30/EncodingAdvance.lean)
absorbs a fixed 57-tick startup into the two exteriors and input patch.

## What this establishes

The program has a real nonhalting case and an all-tick local detector.
It is a decidable comparison. Its signed compiler can predict the zero
dates and prepares the pulse region accordingly. The PC determines how
the same physical progression is interpreted. Changing the test bit
has not been shown to redirect this entire machine. An arbitrary control
table with reusable zero-dependent updates is still open. A
[separate two-counter experiment](../../double/route/README.md) checks how a physical
comparison can change a later register.
