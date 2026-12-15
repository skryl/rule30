# Rule 30 prize problems

**All three questions remain open here.** The [prizes](https://rule30prize.org/)
concern one initial row, black at the origin and white elsewhere. We use

$$
x_0(i)=[i=0],\qquad
x_{t+1}(i)=x_t(i-1)\mathbin{\mathrm{XOR}}\bigl(x_t(i)\lor x_t(i+1)\bigr),
\qquad c(t)=x_t(0).
$$

A prefix of length $N$ includes $c(0)=1$ and ends at $c(N-1)$.
[Rule30.Prize](Rule30/Prize.lean) imports the focused Lean proofs.
[Review of the universality work](guide/prize-transfer.md) explains what
transfers from the counter, stationary detectors, packed computations and
finite observers, and where their hypotheses change the question.

| Question | A result on the actual center | What is still missing |
| --- | --- | --- |
| [1. Can it eventually repeat?](#1-eventual-periodicity) | Any transient and positive period satisfy $T+p\ge32751$. Eventual alternation would require a positive integer orbit with a specific avoidance property. | Exclude an unbounded family of periods and transients, or supply and prove an actual repetition. Even period two is open. |
| [2. Do zeros and ones have equal limiting frequencies?](#2-balance) | Both colors and both directions of change recur with explicit lower bounds. Balance is equivalent to a cancellation estimate for path parities and to a window-energy estimate. | Establish cancellation on the fixed trajectory for every sufficiently long prefix, or prove a failure of balance. |
| [3. How much work does one prediction require?](#3-prediction-cost) | Exact finite state and query costs, and asymptotic lower bounds for precise arithmetic models. | A general time lower bound or a faster algorithm under the prize's computation model. |

## 1. Eventual periodicity

A proposed tail satisfies $c(t+p)=c(t)$ for **all** $t\ge T$ and
some $p>0$. The last 18 bits in the first 32,768 samples first occur
at time 32,750. A generator that revisits a state any earlier repeats
too much of this suffix. A matching construction loops from time
32,751 back to 2,755. [PrizeSuffix](Rule30/PrizeSuffix.lean) checks
both bounds in the kernel and proves `period_32768`. This gives a
bound on **the sum** $T+p$, with no separate bound on $p$.

### A test for eventual alternation

Pack the left half into an integer $z$ with cell $-1$ in bit zero,
cell $-2$ in bit one, and so on. Starting at a late low of a putative
alternating tail the integer would be positive. Its autonomous update is

```text
F(z) = (z >> 1) XOR (z OR (z << 1)).
```

In general the update has one extra XOR at bit zero, namely
$c(t)\land c(t+1)$. It vanishes on any trace without adjacent ones.
[PrizeBoundary](Rule30/PrizeBoundary.lean) proves
`center_period_two_boundary`. Starting at the chosen low, every
odd iterate must be odd and **no iterate can be divisible by four**.
Thus proving that each positive integer eventually hits a multiple of
four would settle period two. This is a sufficient condition, still open.

* [PrizeSurvivors](Rule30/PrizeSurvivors.lean) proves that in **any**
  interval of $2^n$ integers exactly $\mathrm{Fib}(n+2)$ avoid such hits
  at all $t$ with $t+1<n$. Adding $2^n$ flips the parity at tick $n$
  and preserves earlier parities. A hit corresponds to consecutive
  even parities, which gives the Fibonacci count.
* Including the right neighbor reduces the list of possible left
  prefixes of width $2n$ for $2n+1$ alternating samples beginning low
  to at most $7(13/10)^n$ entries. For 41 samples the exact minimum
  packed 40-bit left word is 10,280,866,597. If all cells more than 33
  places to the left are blank, the sharp maximum length is **40**.
  The extremizing seed is given in `alternating_forty_attained`.
* [The period-two gap results](CENTER.md#constraints-that-still-leave-period-two-open)
  force arbitrarily late runs of nine ones followed by three or five
  ones on the left, with one zero between them. They rule out several
  recurrent sequences of such runs. [Other period constraints](HIGH_NOTES.md)
  use plateaus, spatial preimage bounds and counts of distinct phases.

### A uniform bound over different seeds

[PrizeCompatibility](Rule30/PrizeCompatibility.lean) covers every temporal
word of length $n+1$ by at most $(13/8)(34/25)^n$ possible initial
$n$-bit left words. Even the entire right half can be chosen separately
for each left word. At a low sample the right neighbor determines the
left bit. At a high sample its value is masked, but a high right neighbor
forces its next value. Tracking the three cases free, forced high and
forced low gives two recursions for the suffix counts

$$
(F,H,L)\mapsto(F+H,H,F) \quad\text{or}\quad (F,L,F).
$$

Six linear inequalities in `Bound` certify the growth estimate for
arbitrary products. The left neighbor trace and the observed trace then
recover the initial left word by running the local rule sideways.

A sequential generator with at most $k$ states can use at most $k2^k$
distinct infinite output streams. Store its first $k$ bits and choose
the length of a suffix to repeat. Hence, among any $4^k$ consecutive
integers encoding the left half, the fraction admitting such a generator
for the first $2k+1$ samples is at most

$$
\frac{13}{8}\,k\left(\frac{578}{625}\right)^k.
$$

For $k=100$ it is below one tenth. The generator can depend on the input.
`pool_period` also covers eventual periods with $T+p\le k$. These
estimates concern a **family of seeds**. No density estimate here
excludes the particular integer reached by the prize seed.

## 2. Balance

Write $D(N)=\sum_{t<N}(1-2c(t))$. The target is $D(N)=o(N)$.
[PrizeWindows](Rule30/PrizeWindows.lean) proves that for $s\ge8$
there is a zero in $[s,\lfloor8s/5\rfloor)$ and a one in
$[s,\lfloor16s/5\rfloor)$. [The tap argument](Rule30/PrizeTapWindows.lean)
eventually saves any fixed additive amount in the deadlines.

For every $N\ge8(8/5)^k$ the first $N$ samples contain

* at least $k+3$ zeros and $k+5$ ones,
* at least $k+3$ changes, including $\lfloor(k+3)/2\rfloor$ rises
  and $\lfloor(k+4)/2\rfloor$ falls as lower bounds.

[PrizeTransitions](Rule30/PrizeTransitions.lean) also bounds simultaneous
near-repetitions. Write $m_d(n)$ for the number of unequal pairs at
distance $d$ within the first $n$ samples. For positive $d,e$ and
$g=\gcd(d,e)$, subtractive Euclid gives

$$
g\,m_g(\max(0,n+2g-d-e))\le e\,m_d(n)+d\,m_e(n).
$$

In particular two fixed coprime lags cannot both have bounded mismatch
counts. The logarithmic bounds alone permit a color to have zero density.

### What a rare color would imply

[PrizeRigidity](Rule30/PrizeRigidity.lean) bounds exceptional local
patterns in terms of either color's count $w$ in a prefix. Let $E$ count
the ticks when the width $2r+3$ neighborhood centered at the observed
site is neither all blank nor alternating. Then
$10E\le(27r+53)(6w+7)$. If either color had density zero, every fixed
finite window would therefore look like one of the three stationary
backgrounds at a density-one set of times.

There is a sharp limit to estimates from one column's variation alone.
If it changes $m$ times, its left neighbor changes at most $2m+2$ times.
The right neighbor changes at most $5m+9$ times for even $m$, and
$5m+5$ times for odd $m$. [PrizeSharp](Rule30/PrizeSharp.lean) realizes
each maximum with a finite nonempty seed, separately for the two sides.

### Two exact cancellation criteria

[PrizeDiscrepancy](Rule30/PrizeDiscrepancy.lean) gives both equivalences.

1. The first two moving taps are at offsets 3 and 8. Transport to the
   center along rightward paths gives $D(20+8k)=-2+2\,\mathrm{drift}(k)$,
   where each increment pairs signed path parities. `balance_iff_drift`
   shows that sublinear drift suffices and is necessary.
2. Zero-pad the signs outside $[0,N)$ and let $E(N,h)$ be the sum of
   squares of all length-$h$ window sums. Then
   $(hD(N))^2\le(N+h-1)E(N,h)$ for positive lengths.
   `balance_iff_energy` says that for every natural $k$, for all
   sufficiently large $N$, some $1\le h\le N$ must give
   $2k^2 E(N,h)\le Nh^2$. Equivalently, the minimum normalized
   energy must tend to zero. The proof also expresses this energy as
   a weighted sum of lag correlations.

[Joint tap biases](PRIZE_TAPS.md#joint-balance-across-correction-paths)
satisfy an exact squared-sum bound on a common clock cycle. This does
not force the center's own bias to vanish. [PrizeLinks](Rule30/PrizeLinks.lean)
shows that under periodicity, balance is equivalent to equal counts in
one period. Unbounded rises **and** unbounded drops of $D$ over arbitrary
intervals would disprove periodicity, even without proving balance.

## 3. Prediction cost

The [announcement](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/#the-rule-30-prize-problems)
discusses beating linear time. Its formal condition rules out a single
correct machine with finite $\limsup_{n\to\infty}\mathrm{work}(n)/n$.
That would exclude even an $O(n)$ machine. This is stronger than
excluding $o(n)$. We state each bound in its own model.

| Cost | Prefix length | Exact minimum certified in Lean |
| --- | ---: | ---: |
| [Binary linear recurrence order](Rule30/PrizeLinear.lean) | 1,024 | 513 |
| [Time-homogeneous sequential generator states](Rule30/PrizeLinear.lean) | 1,024 | 1,014 |
| [Sequential generator states](Rule30/PrizeSuffix.lean) | 32,768 | 32,751 |
| [Binary-index automaton states](Rule30/PrizeAutomata.lean) | 4,096 | 513 |
| [Worst-case adaptive input-bit probes](Rule30/PrizeQuery.lean) | 32,768 | 15 |

The sequential generator has no external clock. The binary automaton
reads the canonical most-significant-bit-first representation, with zero
encoded as `0`. The query tree sees a padded 15-bit index. Fifteen probes
are logarithmic in the number of outputs covered by that tree.

* `half_order_iff` and `half_states_iff` each characterize nonperiodicity.
  For arbitrarily large $N$ the respective cost would have to be at
  least $\lceil N/2\rceil$. For **joint** output of the center and its
  left neighbor, `pair_states` gives a lower bound of
  $\lfloor N/2\rfloor+1$ states for every length, using the moving front.
* [Binary prediction and queries](PRIZE_TAPS.md) explains why clock
  flips impose state costs on center and correction predictors jointly.
  `full_depth_iff` characterizes nonperiodicity by full query depth on
  arbitrarily late arithmetic progressions at every stride and scale.
* [Scalar arithmetic](PRIZE_POLYNOMIAL.md) requires at least $N/2$
  time-variable occurrences in any exact rational formula on the
  first $N\ge3$ indices. Even after adaptive Boolean tests of total
  path degree $q<15$ over $\mathbb F_2$, some formula on $n\ge15$
  input bits needs at least $2^{n-q-1}$ occurrences. [PrizeHybrid](Rule30/PrizeHybrid.lean)
  proves this via the odd weight of the first $2^{15}$ samples.
  The accompanying approximation bounds are paper proofs.
  Formula leaves, shared-circuit depth, state count and bit probes
  measure different resources.

## Reproduction

Use the [repository toolchain](guide/build.md) with Lean 4.19.0.
`make prize-check` builds the focused entry point, audits theorem
dependencies including private lemmas, and runs the prize tests.
`make check` runs the full library and test suite. `make prize-review`
produces the reference inventory described in the [transfer review](guide/prize-transfer.md).

The following are **finite computations**. The Lean proofs use their own
certificates and do not assume that a search implementation is correct.

```sh
python3 prize_gaps.py
python3 prize_boundary.py window
python3 prize_boundary.py hit --bits 20 --ticks 64
python3 prize_boundary.py alternate --pairs 48 --extra 32 --width 11
python3 prize_discrepancy.py 16384 --window 128
python3 prize_linear.py 131072
python3 prize_automata.py 17
```

The 41-sample boundary search gives 986 possible prefixes in its
relaxation. Every positive integer below $2^{20}$ hits a multiple of
four by tick 50, with witness 525,370. The [larger search](PRIZE_HIT.md)
extends this to all positive integers below $2^{42}$ with maximum
first hit 123. The 96-bit alternating test
starts from 247,818 viable prefixes and leaves none after 80 pairs.
At 16,384 samples the discrepancy is $-170$ and the width-128 energy
is 2,181,224. At 131,072 samples the binary linear order is 65,537,
the sequential generator needs 131,055 states and the binary-index
automaton needs 13,867 states.
