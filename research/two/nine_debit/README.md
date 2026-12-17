# A live nine-state decision can debit an arbitrary-width bank

The [22-turn selector](../nine_alarm/README.md) produces a guarded answer for
any subset of the nine states. Connect its lower continuation directly to
a [binary debit bank](../../../Rule30/DoubleTapePentDebitBank.lean). The answer
selects either a hold or a decrement modulo the bank width. The outgoing
borrow is true exactly when the decision enabled subtraction on zero.

[Receive.resume](../../../Rule30/TwoNineReceive.lean) converts this borrow to a
fresh nine-state packet in 78 ordinary ticks. The commands are 37937
and five copies of 288470. From a negated borrow bit followed by a high
guard, the result is label 2 for borrow and label 1 otherwise. The whole
remaining tape is restored. The proof permits any eastern continuation.

Each [operation](../../../Rule30/TwoNineDebit.lean) takes 364 ticks plus the bank
time, moving the packet 168 sites west. Each even-width block of n bits
with gap g contributes 3209 + 11g + 365n ticks. `Debit.live` proves the
physical source and every updated bit. `Debit.again` makes the next
bank's actual updates depend on the returned label.
[Pipe.cut](../../../Rule30/TwoNinePipe.lean) covers every prefix of a finite
composition, allowing ordinary nine-state devices between banks.

## Replay

```sh
lake build Rule30.TwoNineDebit
python3 -m research two_nine_debit
python3 -m unittest discover -s tests -p test_two_nine_debit.py
```

The example changes only the initial packet. The first four-bit bank
starts at zero and is enabled by label 0. The second six-bit bank starts
at 13 and is enabled by label 2.

| Initial label | First result | Returned label | Second result |
| --- | --- | --- | --- |
| 0 | 15 | 2 | 12 |
| 1 | 0 | 1 | 13 |

The tests also follow three banks of widths 30, 2 and 28 on one orbit.
Each bank is separately supplied and consumed once. Only the borrow
continues in the returned packet. Reuse of an updated wide register
would require additional physical storage.
