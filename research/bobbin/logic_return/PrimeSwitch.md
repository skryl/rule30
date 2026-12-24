# Repeated conditional writes and an unbounded accumulator

Use the [counter layout](PrimeSwitchReplay.md) with header 2204233 and
payload 19. One command takes 12,288 ordinary Rule 30 ticks. Payload
index $j$ means physical site $t-37-j$ at tick $t$.

## A changed bit decides the next write

These readings come from **one uninterrupted row**. Both operations
start the second write with a zero at index 13.

| Commands | First write at index 9 | Second write at index 13 |
|---|---|---|
| 62 → 78 → 110 | 1 → 0 | 0 → 0 |
| 94 → 110 → 142 | 0 → 1 | 0 → 1 |

[Switch.driven](../../../Rule30/BobbinLogicTailPrimeEpochSwitchDrive.lean)
gives this behavior at every rank. After any finite earlier history
of holds and flips, the next operation can flip its target in either
direction. That new bit controls a later write, up to a fixed polarity.
Both outcomes occur with either old target value and any specified
finite higher word. The starting visit witnessing a chosen history
can depend on the history and the data.

## How gates connect

In the replay, ranks 0 through 5 occupy indices 7, 9, 13, 14, 18 and 21.
[Switch.connected](../../../Rule30/BobbinLogicTailPrimeEpochSwitchCascade.lean)
gives an infinite increasing sequence of ranks. Gate $i$ reads three
successive ranks at commands $16\cdot 2^i(k+1)-2$, starting with $k=0$.
Write $X,Y,Z$ for the three cells. Fixed signs $a,l,r,z$ at that gate give

$$
X'=\neg X,\qquad Y'=Y\oplus X\oplus a,\qquad
Z'=Z\oplus z\oplus ((X\oplus l)\land(Y\oplus r)).
$$

The first pair counts modulo four. At every odd visit, the second and
third cells are exactly the next gate's first two cells at its entry.
[Switch.routed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchRoute.lean)
tracks the use of the test result by that next gate.
[Tower.compile](../../../Rule30/BobbinLogicTailPrimeEpochSwitchPatch.lean)
also puts any prescribed finite schedule at a common start time,
leaving the final target and all higher input cells free.

## A natural register with a uniform code

[Register.accumulators](../../../Rule30/BobbinLogicTailPrimeEpochSwitchRegister.lean)
allows any initial two-bit state and any natural $N$. At a chosen rank,
one fixed reversible code works for all inputs and times. Preparing
the finite patch uses fewer than $12+4N$ reference visits at that rank.
Each later visit increments the natural register exactly when
$(X\oplus l)\land(Y\oplus r)$ holds. The least bit is
$Z\oplus(z\land X)$. Higher bits use a
[finite prefix conversion](../../../Rule30/BobbinLogicTailPrimeEpochSwitchReadout.lean)
whose calibration can grow exponentially with the bit index.

The test fires once every four visits. The natural register cannot
steer this controller back through the lower prefix. Independently
controlled counters, branching on unbounded data and halting remain open.

## Reproduce

The [drive tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_drive.py)
compare all 143 command boundaries through tick 1,744,896 against a
native full light cone. They also check two periods of every earlier
history at ranks 0, 1 and 2 with an extra higher digit.
The [register test](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_register.py)
checks a four-bit code on 16 inputs through eight updates. These are
finite checks of the infinite statements.

~~~sh
make orbit_fast
RULE30_PRIME_DRIVE=1 python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_drive
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_register
lake build Rule30.BobbinLogicTailPrimeEpochSwitchRegister
~~~
