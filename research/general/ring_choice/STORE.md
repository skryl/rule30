# Independently placed words on one orbit

A write now insulates its own value from every earlier command. Choose a
word length k. Install any finite string of k-bit writes and blank holds
on an otherwise empty row, one field per command. Each field has its own
read position. At **the same k times**, all positions show the latest
word written at or before their command, with zero as the initial value.
The blank region past the program keeps giving copies of the final word.
Any finite number of these positions works at every sufficiently late
epoch.

[Installation and execution proof](../../../Rule30/RingChoiceStore.lean) ·
[Array layout](../../../Rule30/RingChoiceArray.lean) ·
[Replay](ring_choice_store.py)

## Why the earlier commands disappear

Count initial cells from right to left starting with ray 0. At time t,
ray i is the raw site t−i. A write contains a fixed guard followed by
one high, whose position depends only on the word to write. A hold
is blank. Both fields have the same length, a multiple of the spatial
period of the [broadcast](README.md).

The [guard](../../../Rule30/RingChoiceGuard.lean) has length 5n+2 for n
inverse scans. Start with a length-5n alternating block, using a one at
index i exactly when i+n is odd. Fill the rest with zeros. Advance n
ordinary steps in the moving frame, then take the guard starting at 2n.
Its first 3n cells alternate, starting with zero.

Each [inverse scan](../ring_scan/README.md) sees 010 at the beginning of
its remaining alternating region. This puts the scan into the same
state for **all three** entering states. The [wash proof](../../../Rule30/RingChoiceWash.lean)
spends three cells per scan. The remaining part agrees with the
reference block whose last two cells are always zero, so every carry
into the next region resets to cold. This works even with an arbitrary
prefix, including the remains of older writes. A blank field has no
guard and just continues the previous period.

The [marker proof](../../../Rule30/RingChoicePrint.lean) and
[execution theorem](../../../Rule30/RingChoiceStore.lean) use the
general schedule from the broadcast theorem. The replay finds smaller
schedules by finite search. It also accepts a guard with no marker as
an erase, written `-`. The [tests](../../../tests/python/general/test_ring_choice_store.py)
exercise that variant and deliberately change raw cells before the
guard.

## Four consecutive ticks

Run the following example from the repository root.

```sh
python3 -m research.general.ring_choice.ring_choice_store 1010 . - 1001 . 1111
python3 -m unittest tests.python.general.test_ring_choice_store
lake build Rule30.RingChoiceStore
```

For each ray read at ticks 2^d − 66 through 2^d − 63, d ≥ 4603.
The schedule uses 332 guard cells in a field of 576 cells.

| Ray | Command | Reading |
| ---: | --- | --- |
| 570 | 1010 | 1010 |
| 1146 | Hold | 1010 |
| 1722 | Erase | 0000 |
| 2298 | 1001 | 1001 |
| 2874 | Hold | 1001 |
| 3450 | 1111 | 1111 |
| 4026 | Beyond program | 1111 |
| 4602 | Beyond program | 1111 |

The replay computes the equivalent inverse scans on the finite prefix.
All commands are installed at initialization. The table is ordered by
position. It does not demonstrate a controller issuing writes over
time, or a stationary alarm.
