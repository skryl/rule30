# A written binary result selects the next signed operation

Import `Rule30.TwoRenewBinary`. Names are in
`Rule30.Two.Renewal.Binary`.

The [renewal comparator](../renew_compare/README.md) selects ordinary
INC Y on a match or saturating DEC Y on a miss. DECJZ Y tests
the new value. Its zero branch decrements X while the positive
branch increments X. A final DECJZ X selects either destination.
`program` proves four ordinary source instructions with arbitrary
labels satisfying those instruction shapes.

Both operand banks use conventional unsigned binary, low bit first.
Each place supplies one independently mutable literal. There is no
copy of a digit for detecting a carry. All INC and DEC cases read
the same input bank. Every written bit contributes to the unshifted
result. The operands may be any naturals, supplied before execution.
The construction uses both banks once.

## Physical arithmetic

The input to the low place is packet 0 for INC and packet 4 for
DEC. A low bit d takes three turns with first command
`120128 + 262144*d` and two copies of 140453. It writes the
complement at tick 4, site 3 relative to that turn. Each higher bit
takes seven turns with commands

```
165245 + 262144*d, 140453, 131331, 140453, 140453, 140453, 140453.
```

The literal is at −1. The result appears at +2 after three ticks
and at +1 after four. `wire` proves that toggling the literal
changes the input bit and preserves all later commands. Inverse
preparation can mix several commands on the initial row.

| Entry mode | Packet | Written bit | Exit on 0 | Exit on 1 |
| --- | --- | --- | --- | --- |
| INC carry | 2 | 1−d | done | INC carry |
| DEC borrow | 0 | 1−d | DEC borrow | done |
| tentative zero | 3 | d | tentative zero | done |
| done | 4 | d | done | done |

A final hardwired zero captures positive overflow. A debit from
zero writes all ones, and packet bit 2 reports the underflow.
After saturation the result is zero iff packet bit 7 is clear.
This includes the exact zero after debiting one. `Active.balance`
and `Active.read` give the arithmetic and raw outputs. The next
two commands, 18630 and 140453, use the final packet to set the
sign on X. `pair` certifies both independent reads and updates.

## A consistent alternate execution

Choose an odd debit or an even increment. Let i be **any high bit**
of the supplied operand, counting the low bit as 0. Toggle its
actual result at tick 4 of that digit. `flip_gate` proves that the
packet for the next digit is precisely the one for the opposite
input bit and that all unread material is intact.

* `Active.written` and `Active.changed` identify the new word
  numerically. It differs by exactly 2^i. Earlier inputs and the
  observation at tick 3 remain intact.
* `Deck.Valid.replay` covers any controller that issues either sign
  and any following five-state device. At every subsequent tick,
  the stationary detector agrees with a legal installation using
  the changed operand bit.
* `revised_program` gives exactly the four-step source configuration
  for that alternate Y. `difference` says that X still reads its
  original operand. Its signed result changes precisely for an odd
  debit with all other high Y bits zero. Equivalently Y changes
  between 1 and 1+2^i.
* `sensitivity` adds exactly the condition X ≤ 1 for the stationary
  outcome to change. The intervention is a causality check. The
  ordinary program runs without edits.

## Timing and replay

Write k and l for the numbers of high input bits of Y and X.
The low place and overflow sentinel are additional. For
`T = (10*bit_length(b)+2)*(b+1)` comparator turns, the Y low bit
starts at turn T, X at `T+12+7*k`. Each turn takes 13 ticks and
moves six sites west. `length_pair` and `Deck.budget` give
`S = 2049*(T+7*(k+l)+130)` turns including the stationary guard
and a patch of length `72*S+8` between period-two and blank exteriors.
`whole` proves that the fixed detector fires iff the tick is
`13*S+4`, the comparison misses and X and Y are both at most one.

Python checks a shorter guard. Each replay observes both banks,
the packet pins and the fixed detector in one Rule 30 cone.

```sh
lake build Rule30.TwoRenewBinary
python3 -m research two_renew_binary 1 1 1 0 1 9 --k 4 --l 2
python3 -m research two_renew_binary 1 1 1 0 1 9 --k 4 --l 2 --flip Y 3 write
python3 -m research two_renew_binary 1 1 1 0 1 9 --k 4 --l 2 --flip Y 3 input
python3 -m unittest discover -s tests -p test_two_renew_binary.py -v
```

For X = 1, Y = 9, a miss selects debit. The unedited run gives
Y = 8, X = 2 and no hit. Changing the newly written Y bit at tick
537, site 2323, preserves the observed input 9 and early output 8.
It produces Y = 0, X = 0 and a hit at 5568. The same final word,
X calculation and alarm follow a change to the original input bit
at tick 533, site 2321.
