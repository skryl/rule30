# A conditional arithmetic update and its return path

[Split.coupled](../../../Rule30/BobbinLogicTailPrimeEpochSwitchUse.lean)
allows a finite operand $x$ of any selected width $m$ and an
independent positive natural $y$. At a fixed width, all inputs use
the same sampling schedule, reversible code and periodic exteriors.

Each step advances $x$ modulo $2^m$. Its old value selects hold,
increment or decrement on $y$ from a fixed table. A single Rule 30
cell reports the parity of $y$ up to a constant sign. All lower raw
digits evolve identically for every choice of $y$ at fixed $x$.
For any two lower positions, a common setting of the other lower
bits gives a signed AND selecting change versus hold. This works
with [literal or decoded digits](../../../Rule30/BobbinLogicTailPrimeEpochSwitchArithmetic.lean).

For every width, some $x$ writes the new parity, holds it until a
later gate and uses it to select another raw hold or flip. The
[delay](../../../Rule30/BobbinLogicTailPrimeEpochSwitchRelay.lean)
is between one and $2^m$ steps, independent of $y$. The two outcomes,
the old target and any finite higher raw word can occur together in
every block of $2^w$ consecutive positive inputs starting at
$1+2^w j$, where $w$ covers those sites.

## A three-bit example

With the [forward reference row](PrimeSwitchDecision.md), rank zero
and $m=3$, the observed table is

| Old $x$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Change in $y$ | 0 | 0 | 0 | +1 | 0 | 0 | −1 | +1 |

Start the compiler with controller 3 and $x=6$. At command 78,
payload index 21 is the parity of $y$. At 142 it is the parity of
$y-1$. By 206, index 22 has flipped exactly when this new parity
is one. For $y=1$ the decrement gives zero. For $y=3$ it gives two.
Both outcomes hold index 22, so this readback does **not** test zero.

The [native prefix replay](epoch_switch_prefix.cpp) evolves a closed
64-bit moving window and the periodic east boundary. The
[tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_operand.py)
restart all 64 combinations of $0\le x<8$ and $1\le y\le8$, then
check ten updates using one decoder for $x$ and $y\bmod8$. They
also check all eight combinations of the newly written parity, the
old target and a higher bit. The reference and 64 runs together use
621,256,704 Rule 30 ticks. These are finite checks of the specific table.

~~~sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_operand
lake build Rule30.BobbinLogicTailPrimeEpochSwitchUse
~~~

## Why the arithmetic works and where it stops

Write $P=2^m$. Let $D(n)$ be the raw site of digit $m$ after $n$
increments of the underlying [accumulator](PrimeSwitch.md). The
[split](../../../Rule30/BobbinLogicTailPrimeEpochSwitchAmount.lean)
uses

$$
b(x)=D(x)\oplus D(0),\quad x=n\bmod P,\quad
y=\lfloor n/P\rfloor+b(x).
$$

The compiler uses $n=x+P(y-b(x))$. Every positive $y$ is possible,
and zero is allowed by the split only when $b(x)=0$. Since
$D(n+P)=\neg D(n)$, the first cycle ends at $b(P)=1$. The
[change in the high operand](../../../Rule30/BobbinLogicTailPrimeEpochSwitchTransfer.lean)
is $b(x+1)-b(x)$, including at wraparound. Every decrement is safe.
The table always gains one per cycle. Individual tables can omit
decrements altogether.

The inputs are independently selectable, but this remains a change
of coordinates on one advancing orbit. The return path goes to a
higher site. There is no feedback to the lower operand, independent
second unbounded register, programmable choice of instruction table
or halt detector.
