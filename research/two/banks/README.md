# A write chooses the next bank’s address

[Trace two banks](https://rule30.computer/#circuits?demo=storage&mode=banks&word=50&state=0&t=8192)

Start with two independent two-bit banks X and Y, a clock bit S and
an output bit R. Each 4,096-tick round changes exactly one cell in
each bank and preserves the other. **The bit just written into X
chooses the next destination in Y.** A separate cell then reads exactly
that Y write. This repeats forever, without changing the row by hand.

## Follow the data

Start all six bits at 0. The table uses the 50-cell version.

| Tick | Write in X | X0 X1 | Write in Y | Y0 Y1 | R | Later tick | R then |
| ---: | :---: | :---: | :---: | :---: | ---: | ---: | ---: |
| 4,096 | X0 | 10 | Y0 | 10 | 1 | 7,500 | 0 |
| 8,192 | X1 | 11 | Y1 | 11 | 1 | 11,596 | 0 |
| 12,288 | X0 | 01 | Y1 | 10 | 1 | 15,692 | 1 |
| 16,384 | X1 | 00 | Y0 | 00 | 0 | 19,788 | 0 |

X0 becomes 1 at tick 4,096. That 1 chooses Y1 at tick 8,192.
Y1 becomes 1, so R changes from 1 to 0 by tick 11,596.
At the next round the machine chooses Y1 again. This time it becomes
0, and R stays at 1 through its read. The two columns of R show a
physical XOR read. R can also change between that read and the next
write boundary.

## Why the last write gets read

At a tick t divisible by 4,096, the row starts at physical site t and
has the form `R Y0 Y1 X0 X1 S` followed by a program, low bit first,
then blank cells. Everything to the left is free. The initial six
values are independent. With H = X[1−S], the simultaneous update is

```text
toggle X[S]
toggle Y[H]
invert S
XOR R with bit S + 2X1 + 4X0 + 8Y1 + 16Y0 of the accumulator table
```

On the next round S has inverted, so H now reads the X cell that just
changed. The other X cell is unchanged. Consequently, immediately
after a write, X[S] with the **new** S still holds the address used
for the last Y write.

| Width | Program | Accumulator table | Read delay | Polarity table |
| ---: | --- | --- | ---: | --- |
| 50 | `e3e2d4aba52` | `87dbc995` | 3,404 | `00` |
| 38 | `936e0981` | `057f364c` | 2,760 | `a3` |

Take R at a write boundary. After the read delay its new value is
R XOR Y[X[S]] XOR the polarity bit at S + 2X1 + 4X0, using data from
that boundary. For the 50-cell version the polarity term vanishes.

## Independent checks

In a separate orbit, flip a single X cell at a write boundary. Both
later Y outputs change exactly when that X cell was the last one
written. The effect returns every eight rounds after this one edit.
In another copy, flip either Y cell. R changes at the read exactly
when that cell was selected. No diagnostic changes are part of the
ordinary program.

[TwoBanks.lean](../../../Rule30/TwoBanks.lean) checks both layouts using the
Rule 30 recurrence on 64 packed inputs each. [TwoBanksRead.lean](../../../Rule30/TwoBanksRead.lean)
proves `route`, `selectX`, `selectY`, `persistent` and `direct`.
The [native search](../../../native/bank_search.cpp) tests the complete return map
and all read delays for matching candidates. It uses AVX-512, AVX2 or
a scalar lane on supported compiler targets.

```sh
make bank_search orbit_fast
./bank_search
python3 -m research two_banks
python3 -m research two_banks --compact
python3 -m research two_banks --check
```

## What remains

Information travels from X to Y to R. A change in Y cannot reach X in
this moving layout. The full state returns after eight rounds or
sooner. The [preloaded tape](../../general/routed_tape/README.md) offers a different way
to chain more writes. Both need a way to use growing memory again
on later passes.
