# A generated selector moves a protected register

A Boolean formula $C$ chooses **which physical ray** carries the
second protected digit in an unbounded hierarchy. The same setup
writes $f(A,C)$ there for any chosen binary gate $f$, with an
independent operand $A$. The third protected address also changes.
Everything happens on one ordinary Rule 30 trajectory with a fixed
western background of period 36 and zeros to the east.

Throughout, $X_t(j)$ is physical cell $j-t$ at tick $t$. These
observations move with the register. They are external readings.

## Three literal inputs in 78 cells

For $j<0$ install bit $j\bmod36$ of `0xcae2d4f46`. At $j\ge0$
install bit $j$ of

~~~text
0xc37c7f91c0da0cfc + C*2^65 + 7*2^66 + B*2^70 + A*2^77 .
~~~

Here $A,B,C$ are three independent literal bits. The
[layout and mux theorem](../../../Rule30/BobbinLogicTailPrimeEpochForkBoard.lean)
allows arbitrary continuation from 122 onward. Write $D=A$ if $C=0$
and $D=B$ if $C=1$. At $t=108+6q$ let $d=D\oplus(q\bmod2)$.

| Address | At $t$ | At $t+3$ |
|---|---|---|
| 65 | $C$ | |
| 115 | $C\land d$ | $\neg C\lor d$ |
| 121 | $d$ | $C\lor\neg d$ |

Thus a single address, 121, carries the selected result. On the
interleaved dates $t+3$ the two candidate registers execute
complementary hold and flip operations every six ticks. Even if
**every** initial cell after 65 is arbitrary, the same
[operation theorem](../../../Rule30/BobbinLogicTailPrimeEpochForkOutput.lean)
holds with some initial $D$.

## Which addresses are protected

For each $i$ use delay $p_i=3\cdot 2^i$. After finite settling,
compare the moving row to itself $p_i$ ticks later. The first
difference from the west occurs at a permanent address $J_i$. The
cell there complements after that delay on every tick. Its western
neighbor stays low.

| Selector | $J_0$ | $J_1$ | $J_2$ |
|---|---:|---:|---:|
| 0 | 9 | 121 | 1706 |
| 1 | 9 | 115 | 6185 |

The [carrier](../../../Rule30/BobbinLogicTailPrimeEpochForkWind.lean)
has temporal period three in this frame and a permanent zero at 0.
The altered bit at 1 survives. Reusing the periodic-prefix
obstruction gives a
[strictly increasing hierarchy](../../../Rule30/BobbinLogicTailPrimeEpochForkRails.lean).
[Every finite assignment](../../../Rule30/BobbinLogicTailPrimeEpochForkDigits.lean)
to its first $m$ digits occurs arbitrarily late, recurring every
$3\cdot2^m$ ticks. This holds independently on each of the two
orbits specified by the selector. Address and phase calibration can
differ between them.

A [masked rule](../../../Rule30/BobbinLogicTailPrimeEpochForkMask.lean)
propagates known bits even when neighboring initial data are free.
In particular, a single known high suffices to evaluate an OR.
[After 108 ticks](../../../Rule30/BobbinLogicTailPrimeEpochForkState.lean)
the first 122 rays are in one of four states. Two short checks give
[the first two protected sites](../../../Rule30/BobbinLogicTailPrimeEpochForkSites.lean).
For the [third site](../../../Rule30/BobbinLogicTailPrimeEpochForkThird.lean)
a packed target row specifies each of the four cases. Verify one
12-tick return on its prefix and two flips at the endpoint. Every
column from 121 to $J_2-2$ has a high somewhere in the period.
Each such high synchronizes the next column, so
[one more column converges per period](../../../Rule30/BobbinLogicTailPrimeEpochForkReset.lean).
This finite certificate applies to arbitrary eastern data.

## Generating the selector and writing an operand

The [western contact](PrimeWest.md) places a formula value at address
65 at $T=48M+424$. A [short receiver](../../../Rule30/BobbinLogicTailPrimeEpochForkSource.lean)
arranges precisely the prefix through 65. The selector chooses the
two protected addresses above and the complementary hold and flip
commands indefinitely. The output phase may depend on unknown data
after the contact.

A [longer receiver](../../../Rule30/BobbinLogicTailPrimeEpochForkPulse.lean)
also fixes the phase. During the first 30 ticks after contact, hold
address 64 low. Address 65 reads $C$ XOR the corresponding low-first
bit of a drive word. The drive starts and ends with the prescribed
boundary value, with bit 30 understood to be zero. The 30 ticks
are followed by the original six-periodic selector trace. An inverse
calculation on addresses $-180$ through 64 supplies this drive.

| Desired value for $C=0$ | For $C=1$ | Drive |
|---:|---:|---|
| 0 | 0 | `0x3e7c1164` |
| 1 | 0 | `0x08e91ab4` |
| 0 | 1 | `0x3c76d364` |
| 1 | 1 | `0x2e809a74` |

The kernel checks the actual 246-cell loads and their 138-tick
masked images. The candidate search and inverse derivation are
outside the trusted argument. To execute a binary gate use the
row indexed by $f(A,0),f(A,1)$. The
[input theorem](../../../Rule30/BobbinLogicTailPrimeEpochForkGate.lean)
makes every initial site a constant, a positive formula pin, or
a unary function of $A$. The initial western exterior is phase two
of the same period-36 carrier. At $t=T+138+6q$ the first table
holds with $D=f(A,C)$. The
[protected-address theorem](../../../Rule30/BobbinLogicTailPrimeEpochForkAddress.lean)
identifies this result at $J_1$ itself.

The selector in this layout is supplied once. A [finite instruction
stream](PrimeScript.md) can change the selector and issue new gates
before returning to this hierarchy. A program generating its own
next instructions indefinitely remains open, as does universality.

## Replays and regeneration

The SIMD search tests literal configurations, then a sample of
temporal drives. The direct replay checks every literal assignment,
then all four phase programs with both values of $C$ and a nonblank
eastern continuation. The targets option prints the long certificate
words reconstructed from direct physical samples. The gate option
uses a formula source. Its full mode constructs the entire inverse
program including the phase-two exterior.

~~~sh
make orbit_fast preload_fast
g++ -O3 -std=c++17 research/bobbin/logic_return/epoch_fork_search.cpp -o /tmp/epoch_fork
/tmp/epoch_fork
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_fork --targets
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_fork --gate 7 --full
RULE30_PRIME_FORK=1 python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_fork.py
lake build Rule30.BobbinLogicTailPrimeEpochForkGate
~~~
