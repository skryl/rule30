# One two-counter interpreter with 719 labels

[`Universal.fixed`](../../../Rule30/DoubleRelayBobbinUniversal.lean) gives one
ordinary two-counter program U that accepts every finite source table p
and configuration s through a single natural number N(p,s). Its entry is
always label 3. Only the first counter varies.

    U started at (3, N(p,s), 0) halts  ↔  p started at s halts.

Both sides use the same [instruction set](../../../Rule30/TwoMachine.lean).
`Universal.transition` proves more than agreement on the final answer.
For every nonhalting source instruction, U returns after a positive
finite time to exactly (3, N(p,step p s), 0). If the source instruction
is halt, `Universal.terminal` proves U eventually stops.

This makes a compiler whose output table depends on its source program
usable with a **single fixed table** for arbitrary source machines.
For example, the [expanding array](../bobbin_weave_counter/README.md)
can compile U once and take its input from the one number. The result
here is a source reduction. It provides no Rule 30 realization. The
classical undecidability result for two-counter halting is external to
the Lean proof. The fall-through CM2 convention in
[Dudenhefner, FSCD 2022, Definition 2 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16)
is included by choosing the increment and zero destinations accordingly
and using a halt label for out-of-range targets.

## Input

Read the bits of P from least significant to most significant.
A field containing n consists of n zeros followed by one. Each instruction
has three fields. Concatenate the instructions in increasing label order.

| Instruction | First field | Second field | Third field |
| --- | ---: | --- | --- |
| halt | 0 | 0 | 0 |
| increment X | 1 | next | 0 |
| increment Y | 2 | next | 0 |
| decrement X or test zero | 3 | positive exit | zero exit |
| decrement Y or test zero | 4 | positive exit | zero exit |

The [encoding](../../../Rule30/DoubleRelayBobbinUniversalDefs.lean) computes P
from the table by a right fold. Prepending a field n to r gives
2^n (2r+1). The interpreter stores six nonnegative registers as exponents
in its first counter.

    7^P · 11^X · 13^Y · 2^I · 3^S · 5^T

Initially X and Y are the two source values, I is three times the source
label, and S and T are zero. This is N(p,s). Multiplying by a prime
increments its register. Division by a prime succeeds exactly when the
register is positive. [The divisibility proof](../../../Rule30/DoubleRelayBobbinUniversalPrimes.lean)
is specific to these six primes.

The [inverse decoder](../../../Rule30/DoubleRelayBobbinUniversalRecover.lean)
recovers the complete instance from N. Repeated exact division
[extracts](../../../Rule30/DoubleRelayBobbinUniversalDigits.lean) P, X, Y and I.
P has three set bits per instruction, which determines the number of
labels. Reading triples of unary fields recovers the entire source table.
`roundTrip` proves exact recovery, and `nextInput` repeats it on the
number written by every live interpreter return.

## An interpreter cycle

The [arithmetic table](../../../Rule30/DoubleRelayBobbinUniversalDefs.lean)
has 42 labels. At each live label it tests division by a fixed positive
D. On success it multiplies the quotient by a fixed positive A and takes
the first exit. Failure preserves the number and takes the second exit.

1. [Copy P](../../../Rule30/DoubleRelayBobbinUniversalConsole.lean) by repeatedly
   dividing by 7 and multiplying by 15. This transfers P to S and T.
   Restore P from T by dividing by 5 and multiplying by 7.
2. [Skip I fields](../../../Rule30/DoubleRelayBobbinUniversalSeek.lean) in S,
   decrementing I once per field. Read the opcode. Every read consumes
   one low bit of S. The saved P can supply the whole table again.
3. [Perform the instruction](../../../Rule30/DoubleRelayBobbinUniversalExecute.lean)
   by changing the exponent of 11 or 13. A failed decrement skips the
   positive destination. Read the chosen destination, multiplying by 8
   once per zero in the field. This adds three to I per unit, preparing
   the next search. Clear S and return to the common entry. A halt
   opcode enters a stopping label.

Each [bit read](../../../Rule30/DoubleRelayBobbinUniversalRead.lean) transfers
pairs of S to T by dividing by 9 and multiplying by 5. The remaining
S is zero or one, so one attempted division by 3 reveals the digit and
clears S. Transfer T back to S, leaving the quotient by two and taking
the branch selected by the saved digit.

[The quotient compiler](../../../Rule30/TwoQuotientCompile.lean) expands the 42 labels
into a fixed ordinary instruction table. The second counter is workspace
and is zero at each order boundary. The formal proof establishes 719
labels including a spare halt, entry 3, exact returns, and halting
equivalence in both directions. A spurious intermediate halt is impossible
because a halted configuration is fixed and each live return is active.

## Reproduce

```
lake build Rule30.DoubleRelayBobbinUniversalRecover Rule30.DoubleRelayBobbinUniversalLiteral
python3 -m unittest discover -s tests -p test_double_relay_bobbin_universal.py
python3 -m research double_relay_bobbin_universal
python3 -m research double_relay_bobbin_universal --literal
```

The [default replay](double_relay_bobbin_universal.py) uses the six
exponents directly and batches repeated successful arithmetic orders.
The example starts with P = 1,011,104,040, X = 2, Y = 1 and reaches
halt after 28,277,094,617 arithmetic orders. Materializing the packed
integer would be costly even for this small example.

The literal replay uses the one-instruction halt table and both input
counters zero. Then P = 7 and N = 823,543. It compares the exponent
trace, integer arithmetic and ordinary two-counter execution at each
of the 26 order boundaries. A loop accelerator checks the displacement
of the two counters and every decrement guard on the repeated path.
It reports 29,768,009,946 unit instructions to reach label 173 with
first counter 22,235,661 and second counter zero.
[`exampleExact`](../../../Rule30/DoubleRelayBobbinUniversalLiteral.lean)
proves in Lean that this is the first halt, using the
[penultimate-instruction lemma](../../../Rule30/DoubleRelayBobbinUniversalPrior.lean)
to rule out earlier stops.
The [tests](../../../tests/python/double_relay/test_double_relay_bobbin_universal.py) also compare
the accelerator with raw unit execution on all 42 stages and each input
from 0 through 49, check branch targets, and run a growing loop with
large source counters. A separate [binary replay](../bobbin_universal_binary/README.md)
checks the beginning of the eight-phase implementation.
