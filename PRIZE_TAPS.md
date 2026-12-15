# What the moving clocks imply for binary prediction

Let $c(t)$ be the cell at position zero after $t$ steps from a single
black cell there. We include $c(0)=1$. The [Rule 30 prizes](https://rule30prize.org/)
ask about eventual periodicity, balance and the time to predict $c(t)$.
Here we study two costs for a binary input. One counts the states of a
finite automaton. The other counts how many input bits an adaptive
decision tree reads. **Neither cost gives a linear time lower bound
for unrestricted algorithms.**

## The first 4,096 center bits need exactly 513 states

A deterministic finite automaton with output (DFAO) reads the canonical
binary expansion of $t$ once, most significant bit first. It reports the
bit attached to its final state. The same machine must work on all
$0\le t<4096$. Zero has the one-digit representation $0$. The output
on the empty word and on words with redundant leading zeros is free.

The lower bound uses 512 positive prefixes. For example, appending a
two-bit suffix of value $v$ to prefix $p$ asks for $c(4p+v)$. Prefixes
leading to one state have identical answers on every common suffix.
For each witness, list the answers for suffixes of lengths zero through
three, shortest first, in increasing binary order within each length.
The unobserved entries at the end can be filled with zeros or ones to
give lower and upper bounds on this list viewed as a binary number.
The 512 resulting intervals are disjoint. A separate test using the
input $0$ and extensions of $1$ separates every witness from the
initial state.

[PrizeAutomata.lean](Rule30/PrizeAutomata.lean) checks these comparisons
against the actual orbit in `center_states`. The matching upper proof
`center_attained` replays all canonical inputs through a packed transition
table. The Python search for witnesses lies outside the trusted proof.

| Inputs | Minimum states | Verification |
| --- | ---: | --- |
| $0\ldots4095$ | 513 | Lean lower and upper bounds |
| $0\ldots32767$ | 3,919 | Lean lower bound, Python construction and replay |
| $0\ldots131071$ | 13,867 | Python minimization and replay |
| $0\ldots262143$ | 24,176 | Python minimization and replay |

For the larger samples, [the minimizer](prize_automata.py) visits positive
prefixes in increasing order. An observed response list that extends no
farther than an earlier matching list can use the same state. Each
remaining maximal list requires its own state. Routing a transition to
any maximal extension of its child list works by induction on the
remaining suffix length. Finally the search checks whether any forced
state can serve as the initial state.

[PrizeCensus.lean](Rule30/PrizeCensus.lean) proves the larger lower
bound directly on the packed orbit. For positive prefixes below 2048 it
counts responses through suffix length four. For prefixes 2048 through
4095 it counts responses through length three, skipping any shorter
response list covered earlier. The checker stores a hash for the long
lists and marks their shorter versions too. A collision can only
reduce the lower bound. The 3,919-state Python machine replays all
32,768 inputs.

## Predicting a shifted table

A tail of period $p$ starting at $T$ would admit a single machine with
$T+p$ states for every input length. Keep short prefix values exactly
and reduce later ones to $T+((t-T)\bmod p)$. Appending a bit doubles
the prefix and adds that bit, preserving equivalence under this reduction.
Thus unbounded state requirements would imply nonperiodicity. The
finite values in the table leave this open.

An exact converse holds for the family of shifted tables. Fix an offset
$a$ and length $N$. The machine receives $t$ and predicts $c(a+t)$ for
$0\le t<N$. Its entire description may depend on $a$ and $N$.
[PrizeShift.lean](Rule30/PrizeShift.lean) proves that the center is
nonperiodic exactly when for every $m$ there is a finite table that
requires more than $m$ states, with

$$
a\le B_m=m(2m^2)^m.
$$

Here $B_m$ counts labeled machines. Two different shifts of a
nonperiodic sequence disagree at some index. A single finite length
captures all such disagreements among the first $B_m+1$ shifts.
Conversely a periodic tail gives the same $T+p$ state budget for
all offsets by changing the output assigned to each state.

The moving left edge gives an unconditional two-column consequence.
For some $a\le B_m^2$ one of the center or its immediate left neighbor
requires more than $m$ states on the shifted table of length $B_m^2$,
even when the two predictors may differ. Otherwise two shifts would
use the same pair of machines. The [adjacent-column recovery
argument](Rule30/PrizeLinear.lean) distinguishes these shifts within
the prescribed length. This leaves open which column incurs the cost.

## A lower bound at every clock

Write $z_r(t)$ for the bit at physical site $r-t$. The [clock proof](COUNTER.md)
provides a sequence of moving indices $r_i$ and readiness times
$R_i=(r_i-1)2^i$ with

$$
z_{r_i}(t+2^i)=1-z_{r_i}(t)\qquad(t\ge R_i).
$$

Any binary DFAO that predicts this single moving tap requires at least
$2^{i+1}$ states. In fact the finite interval
$R_i\le t\le(R_i+2^{i+1})2^i$ suffices. If a smaller machine is used,
two of the $2^{i+1}$ consecutive positive prefixes starting at $R_i+1$
reach the same state. Write their distance as an odd number times $2^d$.
Since $d\le i$, appending $i-d$ zero bits multiplies that distance into
an odd multiple of $2^i$. The clock outputs must then be opposite.

The parameter $i$ counts taps. A tap can be extremely far from the
center. The [path calculation](Rule30/PrizeDiscrepancy.lean) identifies
the extra information involved in returning to the fixed center. Let
$P_i(j)$ be the XOR of the OR terms encountered along the $j$ rightward
steps from site $-j$ at time $r_i+j$. Then

$$
C_i(j)=c(r_i+2j)=z_{r_i}(r_i+j)\mathbin{\mathrm{XOR}}P_i(j).
$$

[PrizeTap.lean](Rule30/PrizeTap.lean) proves three tradeoffs. Each
predictor may ignore a finite initial segment.

| Theorem | Inputs and required predictions | Bound |
| --- | --- | --- |
| `affine_product` | Both read $j$. One gives $C_i(j)$, the other $P_i(j)$. | $mn\ge2^{i+1}$ |
| `physical_product` | Both read $t$. One gives $c(t)$ for all late ticks. The other gives $P_i(j)$ when $t=r_i+2j$. | $mn\ge2^{i+1}$ |
| `two_corrections` | Both read $t$. Each gives its correction at the appropriate ticks for one of two taps $k<i$ with $r_k\equiv r_i\bmod 2$. | $mn\ge2^{i+1}$ |

Here $m,n$ count the states in the two machines. In the last row their
center terms cancel. A shift of $2^{i+1}$ physical ticks preserves the
earlier clock and flips the later one.

**If the center eventually repeats** with period $q2^h$ for odd $q$,
then at every tap with $i+1\ge h$ the correction must eventually flip
at lag $q2^i$ in $j$. The lag in physical time is twice as large and
therefore a multiple of the proposed period. This forces at least
$2^{i+1}$ states for the correction alone in either input convention.
Theorems `parity_criterion` and `missed_flips` give sufficient ways to rule
out periodicity. One could exhibit smaller correction machines at
unbounded tap numbers. Alternatively, for every odd $q$ one could find
arbitrarily high taps with arbitrarily late failures of the required
flip. Both conditions remain unproved.

## Joint balance across correction paths

[PrizeBias.lean](Rule30/PrizeBias.lean) gives an unconditional result
for a family of paths, with the center included. Choose any increasing
list of $m$ tap numbers $i<k$ whose positions $r_i$ all have the same
parity $b$. Use $L=2^k$ consecutive values of $u$ starting at

$$
s\ge\max\left(R_{k-1},\left\lfloor r_{k-1}/2\right\rfloor\right).
$$

For a nonempty family $k\ge1$. The physical ticks are $2u+b$.
For each selected tap define

$$
Q_i(u)=P_i(u-\lfloor r_i/2\rfloor),\qquad
A_i(u)=z_{r_i}(u+\lceil r_i/2\rceil).
$$

The transport identity gives $Q_i(u)=c(2u+b)\mathbin{\mathrm{XOR}}A_i(u)$.
Taking the XOR of two corrections cancels the common center.

**Exact joint counts.** Choose the earliest selected correction as a
reference. XOR each later correction with it. Every possible vector of
the $m-1$ relative bits occurs exactly $2^{k-m+1}$ times. If the center
is the reference, all $2^m$ relative vectors occur $2^{k-m}$ times each.
To add tap $i$ to a shorter pattern, pair half-times a distance $2^i$
apart in consecutive blocks of length $2^{i+1}$. Every earlier clock
is preserved and the new clock flips. This halves the number of matches
for either choice of the new bit. See `uniform`.

**Individual biases.** For each observed bit stream use its mean sign,
assigning $+1$ to zero and $-1$ to one. Write $B_C$ for the center mean
on these ticks and $B_i$ for the mean of $Q_i$. Then

$$
B_C^2+\sum_i B_i^2\le 1.
$$

Indeed the sign vectors are mutually orthogonal by the same flip
argument. Apply Bessel's inequality to the all-ones vector.
The proof `bias_bound` works with exact integer sums before dividing
by $L^2$.

Among any $2m$ consecutive taps starting at $a$, at least $m$ have the
same parity of position. Thus, for $m>0$ and $k=a+2m$, **each eligible
window has a tap in this range with $|B_i|\le1/\sqrt m$**. The tap may
depend on the window (`high_tap`). This leaves open
whether a particular correction or the center converges to equal
frequencies.

## Adaptive queries and arithmetic progressions

[PrizeQuery.lean](Rule30/PrizeQuery.lean) allows a tree to choose any
input bit at each step based on earlier answers. The offset $a$ and
stride $d$ are fixed before choosing a tree. The input is the local
index $0\le x<2^k$. Reading every bit gives an upper bound of $k$.
If a table on this domain contains an odd number of ones, the XOR of
all its entries is one. This forces binary polynomial degree $k$
over $\mathbb F_2$. Each bit test raises the degree by at most one
above the greater degree of its subtrees, so worst-case depth is $k$.

The [kernel-checked XOR](Rule30/PrizeHybrid.lean) of the first 32,768
center samples is one. In particular, `center_depth` gives **exactly
15 queries** in the worst case for predicting $c(x)$ directly from
the 15-bit index $x$.

The following are equivalent by `odd_iff` and `full_depth_iff`.

1. The center has no periodic tail.
2. For every positive stride $d$, scale $k$ and threshold $T$, some
   $a\ge T$ gives odd weight for $x\mapsto c(a+dx)$ on $0\le x<2^k$.
3. With the same quantifiers, some such table requires depth $k$.

To see the first implication, slide a window by one stride. XORing the
two window parities leaves $c(a)$ XOR $c(a+d2^k)$. Nonperiodicity
supplies arbitrarily late unequal endpoints, forcing one odd window.
Conversely, an eventual period gives a stride where every sufficiently
late table is constant. Allowing all strides is essential.

A [fresh suffix](Rule30/PrizeSuffix.lean) gives a finite certificate.
For every $d>0$ with $d2^k\le32750$, `center_progression` finds a
full-depth instance entirely within the first 32,768 samples.

The tap supplies a separate all-scale result. Take $2^i$ successive
differences of $C_i$ and $P_i$, starting at $j$ with $r_i+j\ge R_i$.
Their pointwise XOR is the [raw control cell](Rule30/RawCounter.lean)
that toggles the tap. XORing the control over the window leaves exactly
the tap's flip. Thus one derivative has odd weight, and at least one
requires all $i$ probes in the worst case. Under the period hypothesis
above, `periodic_correction` forces full depth for the correction
derivative sampled at stride $q$ on every sufficiently late window.

## Reproduction

```sh
lake build Rule30.PrizeCensus Rule30.PrizeShift Rule30.PrizeQuery Rule30.PrizeBias
python3 prize_automata.py 12 --certificate
python3 prize_automata.py 15
python3 prize_automata.py 17
python3 prize_automata.py 18
python3 -m unittest discover -s tests -p test_prize_automata.py
```
