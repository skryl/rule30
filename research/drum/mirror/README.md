# Drum Mirror

Three independent point writes become three positive one-cell reads on
the same moving lane. Both ends move 18 sites west per 39 ticks.
The output interval is exactly three times the input interval.

| input index | write (tick, site) | read with K = 1 | read with K = 3 | read with K = 4 |
| --- | --- | --- | --- | --- |
| 0 | (8, −1) | (39, −19) | (117, −55) | (156, −73) |
| 1 | (47, −19) | (156, −73) | (234, −109) | (273, −127) |
| 2 | (86, −37) | (273, −127) | (351, −163) | (390, −181) |

For a chosen lag K the same finite strip works for all eight input
words. The first input is bit 0 in Lean and the leftmost digit on the
command line. At the three write times we set the corresponding cell to
the requested bit. Every other update follows Rule 30. At each read we
use the unmodified cell at the given location. With K = 3 or 4, all
three writes finish before the first delivery. No launch and read at
different sites on the same tick have to be reconciled.

## Certificate

For the last read block B = K + 6, prepare sites −1−57B through −1+21B
from a packed integer, lowest bit first. All sites outside can be arbitrary.
After t ticks the certified segment has shrunk by t sites on each side.
An input at block i is then at packed index 57(B−i)−8. A read at block
j = K+3i is at index 57(B−j).

[DrumMirror.lean](../../../Rule30/DrumMirror.lean) proves the shrinking-segment
invariant and the transfer from packed checks to literal cells in the
full row. [DrumMirrorThree.lean](../../../Rule30/DrumMirrorThree.lean) checks
all three constants with kernel reduction and gives the corresponding
row theorems. The search packed eight inputs into AVX-512 lanes and
optimized the initial strip in 13-tick stages. The proof and replay
only need the resulting three constants.

## Reproduce

```sh
python -m research drum_mirror 010 --lag 3
python -m unittest discover -s tests -p test_drum_mirror.py
```

The runner implements a write by flipping the cell when its old value
differs from the requested value. For example, writing 010 on the K = 3
strip takes one flip at (8, −1), followed by two writes that leave the
existing values intact. The final replay checks the three writes and
three reads on one trajectory. The tests compare the fast runner against
a scalar replay with different exterior tails.

This gives a controlled three-bit wire. A physical upstream process
must supply the three assignments. Matching lane coordinates alone
does not guarantee that a producer and a receiver have compatible
neighborhoods. Arbitrary stream length and a self-contained halt alarm
remain open.
