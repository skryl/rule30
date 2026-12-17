# Two debits on the same binary bank

A single Rule 30 orbit subtracts two independently enabled units from
a binary register of any width. Each bit has one opening and two writes
on the **same right-moving ray**. The first result controls both the
second subtraction and its outgoing borrow.

A subsequent operation uses both terminal borrows to authorize zero,
one or two debits of another independent register. With X = Y = 1,
a one-site change to **any** intermediate X digit changes the request
to Y and triggers a stationary detector which otherwise stays silent.

## The physical digit

Use the [five-state packets](../../two_feedback/five/README.md) to transmit a pair of
Boolean borrows. Packed bit zero is the westernmost cell.

| First borrow q | Second borrow c | State | Eight raw cells, packed |
|---|---|---|---|
| 0 | 0 | 3 | 50 |
| 0 | 1 | 4 | 178 |
| 1 | 0 | 0 | 78 |
| 1 | 1 | 1 | 238 |

The data bit d is at site S−1 just west of a packet at S. On tick 3
sites S+2 through S+4 contain `d XOR q, 0, c`. Consequently the very
next local update at S+3 is `(d XOR q) XOR c`.

The first two 19-cell command words are `62380, 494135` for d = 0 and
`264865, 140453` for d = 1. Their choice depends only on d. The first
word has d in bit 18. At tick 26 a packet holds an intermediate state.
A fixed ten-turn map for d restores the borrow encoding. The next
packet appears at S−72 on tick 156, ready for the next digit. The
right continuation beyond the initial eight packet cells is arbitrary.

[At.force](../../../Rule30/DoubleRelayTwicePass.lean) also permits replacing the
first result by any bit u at tick 3. The second result becomes
`u XOR c` and the two borrows become `q AND NOT d, c AND NOT u`.
The complete continuation for subsequent digits survives the replacement.
The [width checks](../../../Rule30/DoubleRelayTwiceBand.lean) certify this for
all sixteen combinations of d, q, c and u. The
[lower-tape proof](../../../Rule30/DoubleRelayTwice.lean) separates the region
outside the edit cone from the two border cells where a check is needed.

## An arbitrary number of digits

Store X from least to most significant digit. If the first packet is at
site S, digit i has these sample coordinates.

| Sample | Tick | Site |
|---|---|---|
| Opening | 156i | S−72i−1 |
| First result | 156i+3 | S−72i+2 |
| Second result | 156i+4 | S−72i+3 |

For 0 ≤ X < 2ᵏ let M, Z be the two words assembled from the staggered
results and Q, C the final borrows. [Bank.run](../../../Rule30/DoubleRelayTwiceBank.lean)
gives both exact balances and zero tests.

```text
M + q = X + 2^k Q      Q = q AND [X=0]
Z + c = M + 2^k C      C = c AND [M=0]
```

In natural-number mode a terminal underflow means the result is
zero. Otherwise use Z. Raw bits always follow the displayed modular
equations. The two passes are interleaved by digit. There is no tick
at which every digit must hold its first result at once.

## Two physical registers and a stationary detector

Take k positive and enable both X debits. The outgoing packet
distinguishes X = 0, X = 1 and X ≥ 2. An ordinary ten-turn map
authorizes the first Y debit exactly when Q is low and the second
when both Q and C are low.

| Opening X | Q,C | Y requests | Natural X after | Natural Y after |
|---|---|---|---|---|
| 0 | 1,0 | 0,0 | 0 | Y |
| 1 | 0,1 | 1,0 | 0 | max(0,Y−1) |
| ≥ 2 | 0,0 | 1,1 | X−2 | max(0,Y−2) |

[process](../../../Rule30/DoubleRelayTwiceRoute.lean) proves these operations
from the same orbit. In complemented notation, the balance
`2^l−1−Y` receives `min(2,X)` credits whenever there is space.
All initial X,Y are independent. The stored digit programs contain no
intermediate results or borrow answers.

[pulse](../../../Rule30/DoubleRelayTwiceAlarm.lean) proves that the common
137-cell detector fires exactly when Y < min(2,X), at a single
date determined by the widths. There are `n = 12(k+l)+126` turns
including the final controller and detector seal. Lean's uniform
padding gives `S = 6·2049n` and date `13·2049n+4`. The Python
replay uses a shorter padding after checking the entire quiet strip.

### Intervention

With X = Y = 1, every first X result is zero. Flip any one at its
listed time and site. The second subtraction now finds a nonzero
value and the source sends two successful debit signals. The Y
opening remains one. Its second debit underflows and the stationary
detector fires. [pivot](../../../Rule30/DoubleRelayTwiceEdit.lean),
`redirect`, `editedPulse` and `contrast` cover every source digit
and arbitrary positive bank widths. For example, at k = 5 and l = 4
the compact replay gives these values.

| Run | Stored first X word | Raw second X word | Y requests | Raw second Y word | Hits |
|---|---|---|---|---|---|
| Ordinary | 0 | 31 | 1,0 | 0 | none |
| Flip X digit 2 | 4 | 3 | 1,1 | 15 | 6686 |

## Scope and replay

These are two writes per bit and a conditional handoff. The circuit
has not been shown to return both changed words to the opening format
for an arbitrary next instruction. This remains a finite two-register
operation.

The Lean namespace is `Rule30.Two.Feedback.Five.Twice`.

```sh
lake build Rule30.DoubleRelayTwiceAlarm
python3 -m unittest discover -s tests -p test_double_relay_twice.py -v
python3 -m research double_relay_twice 1 1 --k 5 --l 4
python3 -m research double_relay_twice 1 1 --k 5 --l 4 --edit 2
```

The Python tests include long carries, arbitrary enables, packet
checks, every first-result intervention on a five-digit source, and
independent absolute-site samples with a one-cell flip.
