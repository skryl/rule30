# Four decrements on the same digits

Enter a binary integer into Rule 30, one literal cell per input bit.
The same right-moving rays show five successive numbers. Every read
date is independent of the input. For any finite register one can
read each complete number on a single row.

```bash
python -m research four 000011
python -m research four 10110110
```

The first example gives

| Read | Digits |
|---|---|
| Input | 000011 |
| First decrement | 000010 |
| Second | 000001 |
| Third | 000000 |
| Fourth | 111111 |

The first two digits also perform a local cycle at ticks 100, 108,
116, 124 and 132. With input `11` these two cells display
`11 → 10 → 01 → 00 → 11`. The write at tick 108 can determine which
of the later decrements affects every higher digit.

## Where to read

Coordinate `j` denotes physical site `j+t` at tick `t`. In these
coordinates the new bit at `j` is its old value XOR the OR of the
next two bits. Digit numbering starts at zero for the lowest bit.

| Digit | Ray | Add to each read date |
|---|---:|---:|
| 0 | 24 | 0 |
| 1 | −125 | 0 |
| k+2 | −829−500k | 324k |

The dates for the [compact replay](four.py) are **552, 558, 570,
582 and 594** before adding the offsets. The initial data bits occupy
exactly these same rays. The theorem
[`Four.stream`](../../../Rule30/FourStream.lean) gives all five streams
on a single unedited orbit, even for infinitely many digits.

For simultaneous readout, choose the slots from
[FourSpacing](../../../Rule30/FourSpacing.lean). Slot zero is zero. The next
slot is the current one plus `2^(1024+500·current)`. Place digit
`k+2` in the higher packet at slot k, and zero-fill the gaps. For
width `n+2`, add the same offset `324·slot(n)` to all five read
dates for all digits. [FourRows](../../../Rule30/FourRows.lean) proves the
successive subtractions, with wrap at zero, on these five rows. The
spacings are enormous. The proof uses periodicity on each finite
prefix of the right-moving frame. The compact Python replay avoids
constructing the sparse layout.

## Timing chosen by two bits

Let the low bits be `u` and `v` in order of increasing significance.
Write `L=u+2v`. Of four decrements, exactly one needs the higher
digits to perform a subtraction. It is number `L+1`.

| Low bits vu | First launch | Second launch | Higher subtraction |
|---|---:|---:|---:|
| 00 | 15 | 315 | 1 |
| 01 | 27 | 327 | 2 |
| 10 | 15 | 339 | 3 |
| 11 | 27 | 351 | 4 |

At the first launch, a 452-cell word holds `v`. Traversal takes 300
or 324 ticks. All four branches leave precisely the same live
four-bit state and the complete 500-cell higher word stream. The
[launch proof](../../../Rule30/FourLaunch.lean) works for arbitrary higher
digits.

The higher stream processes one word every 324 ticks. On entering a
word, a borrow of one continues exactly when the higher digit was
zero. In the word's own clock, the value just before activation is
read at tick 237. The result is present at 243, 255, 267 and 279.
The four possible launch dates turn those relative readings into
the absolute dates in the table.

The arithmetic reduction in [FourArithmetic](../../../Rule30/FourArithmetic.lean)
works for any split into k low digits and a higher stream. In up to
`2^k` subtractions, the higher part has to subtract one just when the
number of subtractions exceeds the original low part. The physical
construction here implements this split for **k = 2**.

## A written cell selects a later operation

Three single-site replacements test how the history matters. They
are optional experiments on separate copies.

```bash
python -m research four 000011 --second 0
python -m research four 000011 --second 0 --high 3 1
```

The first command changes the new digit at tick 108 from one to
zero. At the third read after the input, all higher answers switch
from zero to one. The second command changes another newly written
digit at tick 876. It switches the third answer from `111110` to
`000110`.

The exact laws also cover replacements that cannot be obtained by
just changing the two initial low digits.

1. At tick 1, assign the low cell `NOT a`. Its physical site is 25.
   With no replacement `a=u`.
2. At tick 108 assign the next cell `w`, at physical site −17.
   With no second replacement it holds `v XOR (NOT a)`.
3. At tick `552+324k`, assign the higher digit at index `k+2`
   the value `b`. It was just written from its complement.

Let the higher input be all zero, and for the moment omit the third
replacement. At the second answer every higher ray shows the
complement of a multiplexer. It uses `w` when `a=1` and `v` when
`a=0`. In the early branch the delay is already determined at tick
108. In the late branch the new bit controls it. At the third answer
every higher ray shows `NAND(a,w)`. In the uninterrupted run this
equals `NAND(u,v)`.

With all three replacements, let `N=NAND(a,w)`. The third answer on
the selected higher ray is `b XOR N`. On every later higher ray it
is `N AND (NOT b)`. All these observations have the same fixed
dates as before. [FourFan](../../../Rule30/FourFan.lean) proves these formulas
for any selected index and every later index. It also proves that
using the ordinary three write values leaves the entire row
unchanged.

## Scope

The initial tails can always be the same repeating 500-cell word on
the left and zeros on the right. All of the nonconstant data fit
between them for a finite input. The timing mechanism needs a single
higher borrow for four decrements. A fifth decrement can require
another higher borrow. No indefinite counter or universal computation
is claimed.

The aggregate Lean import is `Rule30.FourFan`.
