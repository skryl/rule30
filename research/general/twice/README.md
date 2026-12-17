# Two decrements on the same digits

Write a binary integer in literal cells of Rule 30. After evolution,
read each digit three times on its original right-moving ray. The
values are the input, its predecessor and the predecessor of that
result, modulo the width. The times and addresses are fixed before
the data are chosen.

```bash
python -m research twice 000001
python -m research twice 000001 --write 2 1
python -m research twice 000001 --low 1
```

The first run gives `000001 → 000000 → 111111`. The second changes
one newly written digit at tick 468. It gives
`000001 → 000100 → 000011`. All higher digits of the second result
change even though their first writes are identical in the two runs.
The third command changes only the low digit at tick 1, switching
which computation gets the borrow.

## Physical data and dates

All coordinates below name rays. Cell `j` at time zero has physical
address `j+t` at time `t`. Its new bit is the old bit XOR the OR
of the next two bits. The simulation packs increasing addresses
into increasing bit indices.

Digit zero is stored at 24. Higher digit `k+1` is stored at
`−281−404k`. Changing any input bit changes that single site of the
initial row. The positive tail is zero beyond 61. A finite word has
the same repeating 404-cell background on its left as any other word.

In the compact schedule let `t=264k` for digit `k+1`, and use
`t=0` for the low digit. Read the same ray at these dates.

| Date | Literal cell |
|---|---|
| t + 196 | Original digit |
| t + 203 | Complement of first result |
| t + 204 | First result |
| t + 215 | Complement of second result |
| t + 216 | Second result |

At every higher digit, at time `t+203`, the incoming first and second
borrow bits can be read two and ten rays to the right of the digit.
If the digit initially holds `b`, with those borrows `x,y`, the
first result is `U=b XOR x` and the second is `V=U XOR y`. The next
borrows are `x AND U` and `y AND V`. This holds for the entire
infinite digit stream, including inputs that borrow forever.

## Why it works

The low digit changes twice on ticks 1 and 2. Its input bit chooses a
launch at tick 15 for zero and 27 for one. In either case the same
higher stream is ready, with an incoming borrow of one. The two
decrements require exactly one subtraction on the higher stream.
The low digit chooses which one. For zero the first decrement borrows
from the higher digits. For one the second decrement does.

Each higher digit occupies a 404-cell word. At launch the corresponding
words have a common phase of a temporal-12 background. The advancing
borrow processes one of them every 264 ticks. In that word's own
coordinates, the raw digit is unchanged at relative tick 177, has
responded to the borrow at 189, and retains that value at 201.
With an early launch, ticks 189 and 201 deliver the two results.
With a late launch, ticks 177 and 189 deliver them instead. The
unread words return in their entirety after every 264-tick step.

The proof checks that the finite windows used here are independent
of every continuation beyond the incoming four bits. It uses
`Packet.Machine` for complete words, and `Stride` for the intermediate
dates. The tiny launch program, the background word and the gate
checks are in [TwiceCore](../../../Rule30/TwiceCore.lean),
[TwiceLaunch](../../../Rule30/TwiceLaunch.lean) and
[TwiceBounds](../../../Rule30/TwiceBounds.lean).

## Testing dependence on a new value

The computation above is autonomous. Three additional experiments
identify how the results are used.

* Replacing the low bit at tick 1 yields exactly the whole row from
  the corresponding changed initial low bit. The new value selects
  the launch time.
* In the delayed branch, change a higher first answer to `v` at its
  ordinary write date. This yields exactly the whole infinite row
  from the corresponding changed input. If its incoming second borrow
  is one, its second answer and the following second borrow are both
  `1−v`. The latter can affect every later second write. The change
  can be repeated at any finite set of distinct digit dates, as proved
  in [TwiceBatch](../../../Rule30/TwiceBatch.lean).
* In either branch change any set of data rays at a common first-answer
  date. Each changed bit flips its own second answer 12 ticks later.
  The incoming borrows are held fixed in this last experiment. The
  data rays are too far apart to influence one another in 12 ticks.

## Three complete rows

A sparse layout puts all digits in an arbitrarily large finite
register on the same three rows. It uses the slots of
[DiamondArray](../../../Rule30/DiamondArray.lean), starting at zero with
`slot(i+1)=slot(i)+2^(512+436·slot(i))`. Place higher digit `i+1`
at word `slot(i)` and fill the gaps with zero digits. These pass
the borrow through unchanged. The large spacing makes the earlier
digits recur in the correct phases when the last is read.

For a register of width `n+1`, one valid date is `T=264·slot(n)`.
Read at `T+196`, `T+204` and `T+216`. The two overflow borrows are
also physical bits at `T+203` in the next word. The theorem
[`Twice.rows`](../../../Rule30/TwiceRows.lean) proves both exact integer
equalities, including overflow. Each read may independently be
deferred by multiples of `2^(512+436·slot(n))`. The compact replay
avoids these enormous spacings.

## Scope

One propagating borrow suffices for two successive decrements. The
late branch lets freshly written digits determine later decisions.
The repeated read dates recover these same two results. There is no
claim of an indefinitely decrementing register, a third subtraction,
or universal computation.

The aggregate Lean import is `Rule30.TwiceBatch`.
