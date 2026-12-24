# Which bits of the accumulating register can control a write?

[Register.addressed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchContext.lean)
extends the [unbounded accumulator](PrimeSwitch.md). Choose any two
logical digit positions $a<b$ and any higher target $m>b$. At the
same phase after each increment, record the logical count $n$ and the
**raw** cell $D$ at rank $i+m+2$. Here $i$ is the controller rank.
The next increment gives

$$
D'=D\oplus z\oplus ((n_a\oplus l)\land(n_b\oplus r)).
$$

The signs and a common setting of the other logical bits below $m$
depend on the chosen addresses. The equation applies whenever those
other bits match. It applies at every such visit, for every initial
controller and natural. [Register.all_lower](../../../Rule30/BobbinLogicTailPrimeEpochSwitchHigh.lean)
proves that the complete toggle table has odd parity.
[Register.occurs](../../../Rule30/BobbinLogicTailPrimeEpochSwitchContext.lean)
shows that every pair of input values, either old $D$ and any finite
higher logical word recur together on **each** execution. A width $w$
covering all those positions gives a recurrence every $2^w$ increments.

## One uninterrupted example

Start with payload 19, forward header 2204233. At command $62+64n$
the first controller has just carried and reads 3. Payload index $j$
is the site at $t-37-j$ after $t$ ticks. The following three operations
share the same row.

| Old target index | Commands to next reading | Condition for a flip |
|---|---:|---|
| 14 | 32 | Index 13 is 1, equivalent here to $n$ even |
| 18 | 64 | Both $n_0$ and $n_1$ are zero |
| 21 | 64 | When $n_1=1$, at least one of $n_0$ and $n_2$ is 1 |

[Register.controlled](../../../Rule30/BobbinLogicTailPrimeEpochSwitchDecision.lean)
gives a physical parity input at every rank, up to a fixed sign.
The [replay](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_decision.py)
checks the three rows for counts 1 through 16, including both old
target values. It evolves a closed moving prefix for 1,150 commands,
or 14,131,200 ordinary Rule 30 ticks. The specific indices and signs
in the table are finite replay results.

~~~sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_decision
lake build Rule30.BobbinLogicTailPrimeEpochSwitchContext
~~~

The circuit never calls the decoder. For general $a,b$, interpreting
the inputs as logical digits can require a growing prefix. The writes
are internal to one register that increments on schedule. The result
does not provide a program-controlled choice of addresses, an
independent writable counter, or a zero test.
