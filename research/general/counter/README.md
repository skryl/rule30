# Two copies from a finite Rule 30 seed

Choose any binary word of length $n$. The [encoder](../../../Rule30/Fanout.lean)
puts a finite patch of width $W(n)$ at site zero between **two blank
tails**. Under the ordinary Rule 30 dynamics, the following statements
hold at every tick $t$.

* An observer on the left can recover the input from just $n$ sites
  inside $[-t,W(n)-1-t]$ and the time.
* An observer on the right can recover the input from the block
  $[t,t+W(n)-1]$ and the time, given the message length.
* These observations are disjoint as soon as $2t\ge W(n)$. The
  intervening cells are unrestricted.
* At multiples of $2^n$ the left block is a literal copy of the patch.
  At multiples of $2^{W(n)}$ both blocks are literal copies. These
  sufficient periods can be much longer than necessary.

The left block itself evolves through all $2^n$ encoded words once per
cycle. Preparing a longer message only adds cells at the right end.

```sh
make clock_fast
python3 -m research fanout 0110 --ticks 215
python3 -m research fanout --search 6 --sites 2000000
```

At tick 215 the 401-cell blocks are disjoint. The four left bits are
`1000`. The two decoders independently return `0110`.

## The left edge of a single seed

Measure coordinate $j$ at site $j-t$ on tick $t$. Write $z_j(t)$ for its
bit. Then

$$
z_j(t+1) = z_{j-2}(t)\oplus(z_{j-1}(t)\lor z_j(t)).
$$

This frame has two useful properties. A prefix depends only on itself,
and two adjacent temporal traces determine the preceding trace.
If the initial row has its leftmost 1 at site zero, then $z_0=1$ and
every negative coordinate stays zero.

**No bounded period can persist arbitrarily far into the row.** Suppose
all coordinates through $4^p$ repeat after $p$ ticks, starting at some
time. Each adjacent pair has only $4^p$ possible traces. Among the
$4^p+1$ pairs ending at coordinates $-1$ through $4^p-1$, two agree.
Recovering predecessor traces shifts that equality to the left until
the later pair ends at 0. This equates the leading 1 with a zero.
See [Clock.Root.no_return](../../../Rule30/Clock.lean).

**Every positive delay has a permanent first difference.** Start at 0
and extend the repeating prefix one site at a time. Once the prefix
repeats after $p$ ticks, the next site's return map acts on a single
bit. If it has settled after one additional period, continue. Otherwise
it has to alternate between 0 and 1 at intervals of $p$, and this
complement relation holds at every subsequent tick. The preceding
site must stay zero, since a 1 would erase the phase difference. The
preceding counting bound guarantees termination for every $p$.

For $p=2^i$, call this coordinate $j_i$. Its period divides $2^{i+1}$,
and the shift by $2^i$ flips it. All earlier taps lie strictly to its
left. Their bits are unchanged by this shift. Starting with any
sufficiently late phase, set the requested bits in increasing order
of $i$, adding $2^i$ ticks exactly when bit $i$ needs to change.
[Counter.scan](../../../Rule30/Counter.lean) proves existence and uniqueness
of the selected phase within a cycle.

## Cutting out the seed

Start the counter with a single 1. At the selected phase, keep coordinates
zero through $j_{n-1}$ inclusive and clear everything to the right. The
empty message uses the single leading 1. Future left-moving readings
are unchanged by truncation. Uniqueness of the phase gives closure of
the code and prefix consistency. To decode, advance the word observed
at the left taps by the remaining time to a multiple of $2^n$.

In the opposite frame, read the block from right to left. Each bit
updates by XOR with the OR of the two earlier bits in that order.
With zeros ahead of the front, this is invertible in one scan.
[RightDecode](../../../Rule30/RightDecode.lean) iterates that inverse.
[Cascade.prefix_period](../../../Rule30/Cascade.lean) supplies the simultaneous
copy bound.

## Measuring the cost

The [packed search](../../../native/clock_fast.cpp) compares two orbits of the single
seed $p$ ticks apart. If their first difference stays at one coordinate
for $p$ updates, [Clock.Tap.found](../../../Rule30/Clock.lean) proves it is the
desired coordinate. A prefix equal at any tick excludes a clock for
this delay throughout that prefix. An out-of-range result is recorded
as `null`. Sites are numbered from zero.

| Delay $p$ | Coordinate | First tick of permanent difference |
| ---: | ---: | ---: |
| 1 | 3 | 2 |
| 2 | 8 | 2 |
| 4 | 29 | 31 |
| 8 | 400 | 501 |
| 16 | 87,867 | 117,324 |
| 32 | At least 2,000,000 | Outside the search window |

These are [numerical results](../../../results/clocks.json). The Lean theorems
apply at every size independently of the search results. The implementation
uses AVX-512, AVX2 or 64-bit scalar words and tests neighboring word and
vector boundaries. The Python demo enumerates one full cycle at the
measured settling time. The Lean encoder uses the proven upper bound
$(j_i-1)2^i$ on that time and selects the phase one bit at a time.

**Limit for universality.** The counter advances autonomously. Each
finite prefix repeats on a computable schedule. Both copies move away
from the origin. No conditional branch, feedback from the wake, or
stationary halting detector follows from the copying theorem.
