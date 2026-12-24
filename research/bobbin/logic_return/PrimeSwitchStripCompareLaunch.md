# A timer result travels west to a remote gate

The [reloading timer](PrimeSwitchStripCompareTimer.md) moves east.
Its first comparison now supplies a bit to a sequence of writes
moving west. Two independent operands can start arbitrarily far
away. They meet that bit and perform a nonlinear update, while the
timer continues to reload.

## The row

Use the timer at reference position 0 with program `S`, zero flag
1, hold 0 and target 0. Its 21 cells occupy sites −1 through 19.
Use blanks to the east. From site −2 westward put the low 107 bits
of `0x48f25e1ac6c3c95b6a38e855e06` in increasing bit order.
Continue with the low 24 bits of `0x4ab0ef` in increasing order,
repeated forever. For any natural number `n`, set two more pins.

| Site | Value |
|---|---|
| −182 − 24n | NOT D |
| −183 − 24n | NOT B |

All three inputs `S,D,B` vary independently on one site each. Adjusting
the distance changes only the addresses of the two western pins.
All other cells are fixed, with no input-dependent timing table.

## The path

1. At tick 4, site 4 holds the comparison answer `A = NOT S`.
   At tick 16 sites 15 through 18 hold `0, NOT A, 0, 1`. The
   next tick writes `R = NOT A` at site 16.
2. At each subsequent tick `t` the current bit at `33−t` has a zero
   immediately to its west. Rule 30 XORs that bit into the value
   two sites west, placing the new result between them.
3. At `T = 107 + 12n`, let `i = −74 − 12n`. Sites `i−2, i−1, i` now
   contain `B, D, R`. At tick `T+1` the middle cell contains
   **B XOR (D OR R)**. The selector `D=0` admits the distant timer
   result. With `D=1` the gate flips `B` independently of that result.

The intervening XOR masks can differ between programs for the
first 18 steps. Their combined action on the launched bit is the
identity for each program separately. From tick 35 onward the mask
bits alternate between 0 and 1 until the gate. There is a direct
sequence of local writes, each taking its predecessor as an input.
The construction uses ordinary Rule 30 throughout.

[Launch.joined](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareLaunch.lean)
checks the period-24 exterior and the complete western half at
tick 35. [Launch.link and far](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareLaunchPath.lean)
give the endless sequence before installing the remote operands.
[Launch.independent and launch](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareLaunchInputs.lean)
and [Launch.flying and contact](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareLaunchApproach.lean)
track the distant pins through their approach.

[Launch.path, gate, remote and concurrent](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareLaunchGate.lean)
prove the physical writes and the continued timer returns.
[Launch.signal and identity](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareLaunchCarry.lean)
also prove a property of the channel by itself. With the western
half of the tick-17 row fixed, **either** incoming value emerges
unchanged before the remote gate. This last statement is a
mathematical check of the channel. The autonomous runs require no
change at tick 17.

The gate is reached after an arbitrarily long flight, including
after arbitrarily many timer returns. This setup transmits the
first result. It does not yet send a fresh result on every return,
or bring the remote write back to the original timer.

## Independent replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_launch 128
```

[The native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_launch.py)
reads every link, both timer gate inputs, the returning packet and
the final gate. With `n=128`, AVX-512 verified all eight pin
combinations through tick 1,644. The write at site −1,611 occurred
after six timer reloads.
[Tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_launch.py)
also cover paths through twelve timer reloads.
