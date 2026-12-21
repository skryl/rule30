# A generated Boolean result enters a western receiver

The [indexed release](PrimeIndexed.md) now writes into an arbitrary
western prefix on one unmodified Rule 30 orbit. Two applications use
the fixed western carrier of period 28 and a blank eastern background.
A [third application](PrimeFork.md) uses period 36 to make the computed
value choose a persistent register address.

## A prescribed half-line and one insertion

Write $X_t(j)$ for physical cell $j-t$ at tick $t$. Let $C$ be a
Boolean formula evaluated by the five-state source with no extra
weighted terms, and let $M$ be its fixed padded offset. Put
$T=48M+424$. This date depends on the program alone.

Fix a target row $z$ and an address $J$. At tick $T$ the constructed
row satisfies

$$ X_T(j)=z(j)\quad(j<J),\qquad X_T(J)=z(J)\oplus C. $$

The [contact proof](../../../Rule30/BobbinLogicTailPrimeEpochReleaseWest.lean)
uses the two possible first trits of the release marker. Their local
actions agree on the whole western receiver except at its endpoint.
Invert the action for $C=0$ over the desired row, together with the
common prefix of the pulse train. The physical input contains this
single receiver and the formula source, with the assignment installed
through positive pins. A
[translation](../../../Rule30/BobbinLogicTailPrimeEpochReleasePlace.lean)
chooses $J$. If $J>0$ and $z$ agrees with the period-28 carrier through
address zero, the initial row has that same carrier at $j\le-28T$.
This follows by
[backward synchronization](../../../Rule30/BobbinLogicTailPrimeEpochReleaseCarrier.lean).

## All sixteen gates

Take $J=8$. At $T$ the eight cells from 1 through 8 read
$1,0,A,1,A,A,0,C$. The independent operand $A$ is selected at
initialization. Every initial cell is a constant, a positive formula
pin, or a unary function of $A$.

The [execution theorem](../../../Rule30/BobbinLogicTailPrimeEpochReleaseRegister.lean)
places this pair in the existing eight-cell register with **any**
finite list of gate programs already prepared to the west. After any
prefix, the two registers have the prescribed values and the remaining
commands are still valid. Gate $g$ writes its truth-table bit
$A+2C$ to the high register. The low register retains $A$ for gates
3 and 12, complements it for 6 and 9, and clears it otherwise.

For the [NAND specialization](../../../Rule30/BobbinLogicTailPrimeEpochReleaseNand.lean),
the first NAND consumes $A,C$. A fixed finite operand list $w$ then
updates the running result by NAND, one bit at a time. Every prefix
of length $k$ is observable at address 8 at $T+7+12k$. The final
value recurs there at $T+8+12|w|+4q$ for every $q\ge0$.

## A high bit of the growing register

Choose $J$ to be digit $i$ of the
[period-28 protected hierarchy](../../../Rule30/TransitWakeCounter.lean).
Calibrate its lower prefix for a requested word, setting the contact
bit to zero. The same formula mechanism
[writes the generated value](../../../Rule30/BobbinLogicTailPrimeEpochReleaseWake.lean)
at that digit. Every four ticks from $T$ onward all digits through $i$
obey the original register transition.

For any two lower positions $a<b<i$, there are common settings of
the other lower digits and signs $l,p,c$ for which the high register
at $T+4$ is

$$ D=C\oplus c\oplus ((u\oplus l)\land(d\oplus p)). $$

Here $u,d$ are the loaded values at $a,b$. This
[selectable operation](../../../Rule30/BobbinLogicTailPrimeEpochReleaseWakeGate.lean)
recurs at every $t=T+4+8\cdot 2^i(k+1)$. At $t+1$ address $J+2$
reads $\neg D$. At $t+2$ address $J+3$ reads
$D\land\neg X_{t+1}(J+3)$. The latter cell thus executes a
clear or complement controlled by the computed high bit.

Formula inputs are individual positive pins for each fixed calibrated
word. Changing the lower word can require recalibration of the whole
receiver. The bounds for general wake calibration are very large.
No polynomial bound on that setup or autonomous generation of the
finite gate list follows. Every readout here is external.

## Replays

The default commands clip the inverse receiver outside the exact
backward light cones of the observations. The full option constructs
the complete finite patch and period-28 exterior. The sampled wake
examples measure first differences at 30, 118 and 214124. The general
Lean statement uses the mathematically defined addresses.

~~~sh
make orbit_fast preload_fast
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_west --program 76e8a
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_west --wake 01 --full
RULE30_PRIME_WEST=1 python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_west.py
lake build Rule30.BobbinLogicTailPrimeEpochReleaseNand Rule30.BobbinLogicTailPrimeEpochReleaseWakeGate
~~~
