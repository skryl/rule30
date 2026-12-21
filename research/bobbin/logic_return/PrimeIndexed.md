# Generated scores select an operation at every register height

The [five-state release](../relay/TWENTY_THREE_PRIME_RELEASE.md)
can feed a growing register. For **each** height $k$, a generated
formula result selects a signed AND on two freely loaded cells
beside digit $k$. The same trajectory computes the operation again
every other tick for a guaranteed interval. Its signs can change.

The [hierarchy theorem](../../../Rule30/BobbinLogicTailPrimeEpochReleaseLadder.lean)
uses a finite row between zeros. All sites in the source are
constants or single assignment pins. The receiver has a fixed
prefix, then the two free cells $D,Y$. There are no edits.

## Low address and two arithmetic outputs

Use the release panel with one change in its setup padding.
For opcode fee $F$ choose $p=9(29+F)\bmod 16$ alignment blocks.
Then $A=(29+F+7p)/4$ is a multiple of four. The program supplies
a weighted score $S$ and an extra Boolean formula result $B$.
Put the new receiver just beyond the panel of 559 rays. Offset
$j$ at tick $t$ means physical site $t-(N+j)$, where $N$ is the
first ray of this receiver.

In increasing ray order the eight initial bits encode $19+32d+128Y$,
low bit first. The literal two-bit address $d$ and bit $Y$ are
independent of all formula inputs. The rest of the receiver is free.
At $T=431+48(A+S)$ define

$$ z=(S-d-2B)\bmod 4,\qquad
Y'=Y\oplus(d\bmod 2)\oplus[d=(S+1-2B)\bmod 4]. $$

| Observed offset | At $T$ | At $T+1$ |
|---|---|---|
| 1 | $\neg B$ | |
| 5 and 6 | $z$ in two bits | |
| 7 | $Y'$ | $Y'\oplus[z\ne 0]$ |

The neighbors controlling the second write are precisely the two
new address bits. The
[gate proof](../../../Rule30/BobbinLogicTailPrimeEpochReleaseAction.lean)
includes two useful special cases.

* With no weighted terms and $d$ a single bit, $T$ is independent
  of the input. The three offsets 5, 6, 7 give $d$, $B\oplus d$
  and $Y\oplus(B\land d)$. On the next tick the target gives
  $Y\oplus B\oplus d$.
* With one unit-weight formula $P$ and $d=0$, the same three cells
  give $P$, $B$ and $Y\oplus(P\land B)$. The target then gives
  $Y\oplus P\oplus B$. Here the release date depends on $P$.

## The higher digits

Start the receiver at numeric value 19 with zeros beyond. In
the two-tick shifted physical board the first 39 preparation
ticks act on this receiver, followed by $A+S+8$ complete
48-tick clock periods and the eight ticks coding $B$.
The [rotation proof](../../../Rule30/BobbinLogicTailPrimeEpochReleaseOrbit.lean)
derives this order from the original panel trace.

Let $R_k$ be the first position where the prepared receiver differs
from its image under $2^k$ complete periods. A last high bit moves
two rays on every tick, so the difference exists. Lower positions
are unchanged. The position $R_k$ itself flips at every such
advance, even after either marker. The [first difference proof](../../../Rule30/BobbinLogicTailPrimeEpochReleaseLevels.lean)
and [dyadic digit theorem](../../../Rule30/BobbinLogicTailPrimeEpochCycleWords.lean)
give

$$ k+5\le R_k\le 82+96\cdot2^k,\qquad R_k<R_{k+1}. $$

At a fixed marker choice, the first $k$ digit values agree if
and only if the clock counts agree modulo $2^k$. Every $k$-bit
word occurs. This describes a permutation of the binary words.
The digit values need not equal the individual binary digits of $S$.

## A later command selected by a high digit

Choose $n=R_k$ and hold the receiver fixed through $n$. Put literals
$D,Y$ at $n+1,n+2$ and leave all higher positions zero. Choose a
formula $P$ with weight $2^k$ and take $B=0$. The output
[holds on one ordinary trajectory](../../../Rule30/BobbinLogicTailPrimeEpochReleaseDelay.lean)
for every assignment. A single parity $e\in\{0,1\}$ works
simultaneously for all inputs. Put $j=e+2g$ for $2j\le n$.

| Offset | At $T+j$ | At $T+j+1$ |
|---|---|---|
| $n$ | $P\oplus l$ | |
| $n+1$ | $D\oplus m(P)$ | |
| $n+2$ | | $Y\oplus c\oplus((P\oplus a)\land(D\oplus b))$ |

Here $a,b,c,l$ and the one-bit function $m$ can depend on the
chosen receiver, program and $g$. They are fixed across all
assignments. The physical neighbor rule uses the first two cells
to update the third. The bound guarantees at least
$1+\lfloor(k+3)/4\rfloor$ such writes. The
[general version](../../../Rule30/BobbinLogicTailPrimeEpochReleaseDelay.lean)
also handles any two scores differing by $2^k$ at a fixed marker.

The reason for the alternating outputs is a Boolean parity identity.
The target always equals $Y$ XOR a function of $P,D$. Across the four
settings of $P,D$, the OR of the two neighboring bits has odd parity.
For one value of $P$ the OR is constantly high, and for the other
value it follows the wire or its complement. The four-entry parity
of the target function therefore flips on every tick. Odd parity
means the function is a signed AND. This
[argument](../../../Rule30/BobbinLogicTailPrimeEpochReleaseParity.lean)
applies while the release boundary is too far away to send a new
input to the chosen digit.

For fixed $P$ the [setup and time bounds](../../../Rule30/BobbinLogicTailPrimeEpochReleaseHigh.lean)
are linear in $2^k$. The weight itself is unary. Thus high selections
can cost exponentially much in the digit index. The date of a
high selection depends on the generated bit. These are external
observations on moving rays. The proof supplies neither an intrinsic
halt signal nor independently chosen operations on each revisit.

## Replays

Build the native runner with `make orbit_fast` and run from the
repository root.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_release --all
python -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_release --digit 4
```

AVX-512 full-row runs checked 64 assignments of the low address
circuit and all eight triples $(P,D,Y)$ at each of the first five
heights. The observed positions and delays from $T$ were as follows.

| $k$ | $R_k$ | Signed AND output delays |
|---:|---:|---|
| 0 | 5 | 2 |
| 1 | 6 | 1, 3 |
| 2 | 9 | 1, 3, 5 |
| 3 | 10 | 1, 3, 5 |
| 4 | 12 | 1, 3, 5, 7 |

The [runner](bobbin_logic_return_tail_prime_epoch_release.py) checks
both candidate arrival dates on the same orbit in the high-digit
test. No formula evaluation or output-dependent rewiring enters
the initial row.
