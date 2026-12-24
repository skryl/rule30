# Two counter programs and a generated zero test

The experiments below are finite replays of the
[Epoch counter switch](bobbin_logic_return_tail_prime_epoch_switch.py).
Every sample comes from an ordinary Rule 30 light cone. The simulator
does not reset cells or supply commands after initialization.

## Two registers and a work cell

Ray $r$ means physical site $t-r$ at tick $t$. In increasing ray order
install 15981 in 14 bits, then one of the 23-bit headers below, then a
payload starting at ray 37. All numbers have their low bit first.
Use zeros beyond the payload. Sites 1, 2, … repeat
`00010110110000101101` in increasing site order.

| Header | Selector 0 | Selector 1 | Next selector |
|---|---|---|---|
| 2204233 | Increment left | Increment right | Complement |
| 6562241 | Decrement right | Decrement left | Unchanged |

One command takes 12,288 ticks. The unchanged counter keeps its value
and the selected counter wraps modulo four. The first eight payload
bits are selector, right low, left low, left high, right high, marker,
work and a higher digit. The native replay checks the returning header
and all eight outputs on each of the 512 program/input combinations,
with extra data farther west.

## A result selects a later write

For header 2204233 use initial payload $19+64B+256D$. At commands
$j=0,4,8,12$ the right counter is incremented. Let $Z$ mean that this
**new** value is zero and let $M$ be the marker at command $j+1$.
The four observed pairs $(Z,M)$ are $(1,0),(0,1),(1,1),(0,0)$.
At $T=12288(j+2)$ the marker has changed to $M\oplus Z$.

| Tick | Work bit at payload index 6 |
|---|---|
| $T$ | $B$ |
| $T+1$ | $B\oplus\neg(Z\land M)$ |
| $T+2$ | $B\oplus M$ |

The next sampled operation starts with the work bit restored.
At $T+2$ the cell at index 7 toggles relative to $T$ exactly when
$Z=0$ and $M=B$. The replay also tests its use by index 8 at $T+3$.

With $B=0$ the two values of $D$ give a further comparison on rays
44 and 46, payload indices 7 and 9. At commands 14 and 30, call these
two bits $F,Y$, with $F$ least significant. After 26 ticks they show
$F+2Y+1$ modulo four for $D=0$, and $F+2Y-1$ modulo four for $D=1$.
The result seen 26 ticks after command 14 is the input at command 30,
after all intervening ticks.

## Reproduce

~~~sh
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch --all --width 1
RULE30_PRIME_SWITCH=1 python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch
~~~

The long tests use 32 commands per row. The two counter programs still
follow fixed selector schedules. These runs do not establish a branch
that chooses the next instruction from the zero test, independently
controlled unbounded counters, or universality.

## A general lemma for higher data

The [dyadic register lemma](../../../Rule30/BobbinLogicTailPrimeEpochSwitchChain.lean)
takes an explicit hypothesis. At level `i` a bit has to complement
itself every `2^i` visits. Observe level `i` at visit
`t + 2^i − 1`. Over the next `2^i` visits the first higher digit
receives a signed XOR, and the second receives a toggle controlled
by a signed AND. They then serve as the next control and operand.

The signs are fixed for a given earlier history of holds and flips.
For every such history of length `i` and any `m` further operand bits,
exactly one starting residue modulo `2^(i+m)` realizes that combination.
The lemma permits choosing the starting visit. A physical application
must prove the complement law and account for how the launch is chosen.
