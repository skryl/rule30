# Two successive decrements on one row

The [serial subtractor](BORROW.md) emits the result of one subtraction
in a series of cells. Here the first difference bit is used by a second
subtraction before the next input bit arrives. Both borrows advance to
the next digit. The input can have any finite width. The two answers
are interleaved in space and time.

With n bits, two command bits g and h, and input N, the answers are
`N − g` and `N − g − h`, both modulo 2ⁿ. The final two borrows record
the two underflows. With both commands on and n positive, the first
borrow detects N = 0 and the second detects N = 1.

| Input, conventional order | First | Second | Borrows |
| --- | --- | --- | --- |
| 0000 | 1111 | 1110 | 10 |
| 0001 | 0000 | 1111 | 01 |
| 0010 | 0001 | 0000 | 00 |
| 1101 | 1100 | 1011 | 00 |

## The physical interface

The [initializer](../../../Rule30/LampStopBorrowDoubleBoard.lean)
places 12n cells immediately west of an anchor j. This strip depends
only on the input. It encodes an incoming diagonal stream in pairs,
least significant bit first. The two packets in digits 2a + b are
`000000` for bit 0 and `313330` for bit 1. The six cells beginning
at j are `0, g, !g, !g, 0, !(g XOR h)`. All other cells can be
arbitrary, including fixed periodic tails.

Follow three pairs on neighboring left-moving diagonals. Pair A starts
at sites j and j + 1 on tick zero. B starts at j + 1 and j + 2 on tick
one. C starts at j + 2 and j + 3 on tick two. Each pair moves one site
west per tick. A, B and C at their respective starting times are
`0g`, `11`, and `0(!h)`.

To update the staggered pairs, apply Rule 30 to the incoming pair
and A, then the new A and B, then the new B and C. The latter two
updates occur one and two ticks later. The [local proof](../../../Rule30/LampStopBorrowDouble.lean)
allows the second bit of B to vary at each block boundary.

Let q be the input bit, r = q XOR g, and s = r XOR h. Within a
six-pair packet, one update gives A = `0r`, B = `1(!r)`, C = `rs`.
After all six updates the same interface returns with new borrows
`g AND !q` and `h AND !r`. The ordinary run needs no external edits.

| Observation for digit i | Tick | Site |
| --- | --- | --- |
| r from the first subtraction | 6i + 1 | j − 6i |
| !r at the relay | 6i + 2 | j + 1 − 6i |
| r, s side by side | 6i + 3 | j + 1 − 6i and j + 2 − 6i |
| Final first borrow | 6n | j + 1 − 6n |
| Complement of final second borrow | 6n + 2 | j + 3 − 6n |

[The readout proof](../../../Rule30/LampStopBorrowDoubleRead.lean)
covers every i below n. The final observation dates and positions
depend on n. The proof uses scheduled observations. It gives no fixed
halt signal and no unbounded sequence of operations on the same word.

## Does the second operation use the first?

[Change one cell](../../../Rule30/LampStopBorrowDoubleTrial.lean) at
the first observation for any digit, replacing r by e. Two ticks later
the adjacent output is exactly `e, e XOR h` with the incoming h for
this digit. Both borrows update as if e were used, and the rest of
the operand remains available to the same circuit. This test
distinguishes an actual handoff from two independent computations.

## Replay

Supply the least significant bit first. The example uses input 2 on
four bits. It gives strings `1000` and `0000` for 1 and 0.

```sh
python3 -m research.general.lamp_stop.double_borrow 0100
python3 -m research.general.lamp_stop.double_borrow 0100 --flip 0
python3 -m unittest tests.python.general.test_lamp_stop_double_borrow
```

The tests include all words up to length five, single-cell changes at
every position of five six-bit words for all four control settings,
and bit-parallel replays of words up to 2,050 bits with the native runner.
