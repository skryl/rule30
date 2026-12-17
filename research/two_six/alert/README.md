# A stationary receiver for the shared decision

Any finite two-counter table and any legal base-six register record
can be loaded on one row with blank tails. The word **1001 at sites
0 through 3** is absent on ticks 0 through 12. At tick 13 it occurs
exactly when the destination instruction is HALT. The very same
decision continues into the [serial selector](../chain/README.md),
which emits the next program label and both registers.

One cell controls both observations. Change **site 6 on tick 1**
and continue ordinary Rule 30. The receiver still stays quiet
through tick 12, reports the other exit on tick 13 and the entire
remaining stream follows that exit. For a nonzero test changed to a
zero result, the alternate stream keeps the register. For a forced
positive result on zero, division rounds down and may leave the
set of valid register encodings.

**The receiver has a deadline.** Even on a source loop that can
never halt, a later occurrence is possible. The [checked
counterexample](../../../Rule30/TwoSixAlertLimit.lean) gives the first false
hit at tick 38. All of these statements concern one instruction.

## Construction

Place the following 25-bit program word from site −19 to site 5,
low bit first. Each of the two program bits indicates whether the
corresponding destination is HALT. Both are known before the test.

| Positive destination | Zero destination | Program word |
| ---: | ---: | ---: |
| 0 | 0 | 33133439 |
| 0 | 1 | 32027479 |
| 1 | 0 | 33133582 |
| 1 | 1 | 25235380 |

For an X test place the least digit's low bit and zero at sites
6 and 7. For Y use the two bits of the least digit modulo three.
In both cases put the complement of site 6 at site 8. These input
bits are never both high. An increment uses 00, a halt uses 10.
The high site 5 turns the first update of site 6 into NOR. Thus
the new site 6 reports a positive register. Halt and increment have
the same destination on both arms.

[The local proof](../../../Rule30/TwoSixAlert.lean) checks the stationary
receiver and the two handoff cells for all four program words,
all three input pairs and both forced values. At tick 13 the
choice is at −6 with a fixed one at −5.

Below site −19 a [triangular inverse](../../../Rule30/TwoSixAlertLoad.lean)
prepares the serial selector for that same tick. This preparation
is independent of the two NOR inputs. Site 5 shields the lower
cells from both inputs on tick one. Even replacing site 6 at that
point cannot reach the next block's data before they are due.

The [integrated result](../../../Rule30/TwoSixAlertRun.lean) covers all
operand lengths. With M labels and n digits, let L = 2 + M + 3(n + 1).
The initial support is contained in [−19 − 16L, 8]. For i from 0
through L − 1, take the bit at tick 13 + 8(i + 1) and site
−2 − 8(i + 1). This is the original serial format, starting with
the bit and trit convention, the destination halt bit, a one-hot
program label, and n + 1 digit triples. An external reload is still
required to execute a further instruction.

## Replay and boundary test

```sh
lake build Rule30.TwoSixAlertLimit
python3 -m research two_six_alert 0 1
python3 -m research two_six_alert 0 1 --flip
python3 -m unittest discover -s tests -p test_two_six_alert.py
```

The example program is DECY(1,0), HALT. From X = 0, Y = 1 the
ordinary branch reports at 13 and sends label 1 with magnitude 1.
A single edit sends label 0 with unchanged magnitude 3, with no
hits through the deadline.

From X = Y = 0 this same program loops. The late hit is proved
against the actual encoder by matching its first two serial stages
to a short finite cone. Rightmost disagreement persists in the
moving frame, so these two matches and the known header determine
the whole relevant input suffix. That suffices to check every
stationary reading up to tick 38, without expanding the triangular
loader. The [scalar tests](../../../tests/python/two_six/test_two_six_alert.py) also replay
both paths through the final emitted digit. The [cross-check](../../../tests/crosscheck.py)
compares all 24 receiver trials and the late-hit input suffix.
