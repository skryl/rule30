# Binary cost of exact integer programs for the Rule 30 center

[Problem 3](https://rule30prize.org/#problem3) concerns one center output
given its time index. Write $c(t)$ for the center from the single black
cell, with $c(0)=1$. Here an integer register holds the numerical value
of the binary input. Intermediate results can be shared. The lower bound
charges the lengths of actual operands, including operands that depend on
the input.

**Main result for this model.** Consider $N$ consecutive indices, in a
range containing both colors, and let $s$ be the smaller color count.

| Allowed control | Lower bound for sufficiently large $N$ |
| --- | --- |
| All inputs follow the same arithmetic path | At least $N/2^{21}$ charged bits on some input |
| Adaptive tests for equality to zero | At least $s/2^{21}$ charged bits on average. For padded Rule 30 inputs of $n\ge48$ bits, at least $n^2/1024$ charged bits on some input |
| Adaptive parity tests of computed registers, with bounded loss of binary precision | Linear worst-case cost under the residue condition below |
| Up to 14 adaptive input-bit probes as the only control | Linear worst-case cost for padded Rule 30 inputs by [the subcube argument](PRIZE_PROBES.md) |

Each row has its own control hypothesis. The $N/2^{21}$ and $s/2^{21}$
estimates hold for **any** nonconstant binary output on such an interval. The
[Lean proofs](Rule30/PrizeDivisors.lean) check the machine invariants and
the finite certificates. The asymptotic bounds below are paper proofs.
They leave the cost of unrestricted binary algorithms open.

## Operations and cost

A program may use any finite number of integer registers, integer
constants, addition, subtraction, multiplication and **exact** division.
A division of $a$ by $b$ must have $b\ne0$ and return an integer $q$
with $a=bq$. Register addresses and instructions are fixed at each node.
A branch selects the next instruction by a specified test. Equality of two
registers can be tested by subtracting them and testing zero. A different
program may be chosen for each input range. It must terminate correctly
on every input in the range, subject to any specified error allowance. A terminating machine of this
kind can also be unrolled over a finite set of inputs.

For each execution let $D$ be the signed product of all its divisors and
$E$ the signed product of the nonzero operands of zero tests. Empty
products are one. Charge each such operand $v$ its unsigned binary length
$1+\lfloor\log_2|v|\rfloor$, and call the sum $C$. All other operations
are free for this lower bound. The Lean theorem `Runs.cost` gives
$0<|DE|\le2^C$. A model charging more for these operations inherits the
bound. For the asymptotic results, even paying once per **distinct**
nonzero operand used on a run suffices, as explained below.

The model supplies no floor division with a remainder, signed order tests,
arbitrary access to bits of intermediate integers, or input-addressed
lookup. These operations can break the congruence argument. It also gives
no lower bound for a unit-cost instruction acting on arbitrarily many bits.

## Why a change of output costs divisors

Compare two executions on inputs $i,j$ and set $m=|i-j|>0$. Until their
control paths separate, let $A$ be the product of divisors already used
by the first run. For every corresponding register pair $u,u'$,

$$
m\mid A(u-u').
$$

Initially only the input register can differ. Sums and differences preserve
this property. Products preserve it by
$uv-u'v'=(u-u')v+u'(v-v')$. For exact divisions $a=bq$ and $a'=b'q'$,

$$
b(q-q')=(a-a')-(b-b')q'.
$$

Thus the updated multiplier $Ab$ suffices for the first execution.
Independently the second execution uses its own divisor product. There is
no assumption that corresponding divisors are equal or coprime to $m$.

* **Same path.** If the final answers are different bits, their difference
  is $1$ or $-1$. Hence $m$ divides $D$ at **each** endpoint.
* **First different zero test.** One tested value is zero. At the other
  endpoint the product of its nonzero tested value and its previous
  divisors is a multiple of $m$. Thus $m$ divides $DE$ at **at least one**
  endpoint. This argument stops at the first divergence. Later branches
  or register values need not agree.

In `Rule30.PrizeDivisors`, see `Together.divide`, `Runs.same`,
`Runs.different`, `Runs.lag` and `Runs.crossing`. The different-path theorem
uses the zero-test-only control hypothesis. It would be incorrect to apply
that conclusion to an arbitrary branch.

### Self-contained finite certificates

On a shared path, for each fixed $i$, the least common multiple of
$|i-j|$ over oppositely colored indices $j$ divides $|D(i)|$. Using
`PrizeLinear.history` and `decide +kernel` on that lcm gives the following
two checks. They need no prime-distribution theorem.

| Input range | Fixed input | Strict lower bound on $\lvert D\rvert$ | Charged bits | Lean theorem |
| --- | ---: | ---: | ---: | --- |
| $0,\ldots,1023$ | 0 | $2^{1031}$ | at least 1,032 | `padded` |
| $512,\ldots,1023$ | 1023 | $2^{482}$ | at least 483 | `canonical` |

The first row allows leading zeros and the second uses exactly ten
canonical input bits. Both assume the entire indicated range follows one
path and gives the correct answers. The finite lcm argument counts
divisor multiplicity. The distinct-operand refinement applies to the
prime-edge argument below.

**Arbitrary adaptive zero tests.** On $[a,a+N)$ let $M_d$ count
opposite-color pairs at distance $d$. For $N/2\le d<N$ these pairs
have disjoint endpoints. The smaller member of each pair is below
$a+N-d\le a+d$, and the larger member is at least $a+d$. Each endpoint
has at most one partner on the other side. The crossing
invariant charges a factor $d$ to at least one endpoint of each pair.
Consequently

$$
B=\prod_{t=a}^{a+N-1}|D(t)E(t)|,\qquad
\operatorname{lcm}_{\lceil N/2\rceil\le d<N} d^{M_d} \mid B,
\qquad B\le 2^{\sum_{t=a}^{a+N-1} C(t)} .
$$

This uses the full multiplicities of operand occurrences. There is no
coprimality requirement on the lags. The calculation in `Executions.lower` uses packed XORs to locate
mismatches and counts bits by a table checked on all 256 byte values.

| Input range | Lower bound on total charged bits | Lower bound on maximum charge | Lean theorem |
| --- | ---: | ---: | --- |
| $0,\ldots,1023$ | 219,716 | 215 | `padded_zero` |
| $512,\ldots,1023$ | 53,705 | 105 | `canonical_zero` |

The Lean theorems prove the totals with `decide +kernel` for the numerical
inequalities. The maximum bounds follow by rounding up the respective
averages. These rows allow the control paths to vary with the input.

## A quadratic lower bound in the input length with arbitrary zero tests

This result is elementary and unconditional. Take all padded $n$-bit
inputs with $n\ge48$. Set $N=2^n$, $k=\lfloor n/16\rfloor$ and $X=2^k$.
Let $s_X$ be the smaller color count in the **first $X$** samples.
Let $C_{\max}$ and $C_{\rm av}$ denote the maximum and uniform mean
cost over all $N$ inputs, allowing arbitrary equality-to-zero branches.
Then

$$
C_{\rm av}+\frac{s_X}{X}C_{\max}\ \ge\ \frac{s_X n}{16},
\qquad
C_{\max}\ \ge\ \frac{n^2}{1024}.
$$

The second bound is quadratic in bit length and much smaller than
linear in the numerical index. The argument still works if each distinct
charged operand is paid for just once per execution.

**Separated inputs.** Take the larger color class $G$ in $[N/2,N)$,
so $|G|\ge N/4$. Choose $s_X$ indices $A$ in $[0,X)$ of the other color.
For each $a\in A$, the distances $m=j-a$, $j\in G$, are distinct,
at least $N/4$ and less than $N$. Give each distance the weight

$$
w(m)=\sum_{p>X,\ p\mid m}\log_2 p,
$$

counting each prime only once. We claim
$\sum_{j\in G}w(j-a)\ge Nn/16$ for every $a\in A$.

Indeed, $\sum_{j\in G}\log_2(j-a)\ge N(n-2)/4$.
For a prime $p$, at most $N/p^r$ of the distances are multiples of
$p^r$. The total loss from deleting all primes at most $X$ and all
repeated factors of larger primes is therefore at most

$$
N\left(
\sum_{p\le X}\frac{\log_2 p}{p-1}+
\sum_{p>X}\frac{\log_2 p}{p(p-1)}
\right).
$$

On $2^{h-1}<p\le2^h$ the sum of prime logs is at most $2^h$, since
their product divides $\binom{2^h}{2^{h-1}}\le2^{2^h}$. Dividing by
$p-1\ge2^{h-1}$ bounds the first sum by $2k$. For the second, divide
also by $p>2^{h-1}$ and sum $\sum_{h>k}2^{2-h}=2^{2-k}\le1/2$.
The remaining weight is at least $N(n/8-1)\ge Nn/16$, as claimed.

**Who pays.** The first-difference or same-path invariant makes each
prime in $w(j-a)$ divide a charged operand at one of the two endpoints.
At fixed $j$, any $p>X$ occurs for at most one $a$, since distinct
anchors differ by less than $X$. At fixed $a$, such a prime occurs
for at most $N/X$ choices of $j$. Therefore

$$
s_X Nn/16
\ \le\ \sum_{j\in G} C(j) + \frac{N}{X}\sum_{a\in A} C(a).
$$

Dividing by $N$ proves the first inequality. In particular
$C_{\max}\ge s_X n/32$.
For the single black cell, [the prefix-count theorem](Rule30/PrizeWindows.lean)
gives $s_X\ge k$ by using $k-3$ scales, since
$8(8/5)^{k-3}\le2^k=X$. Now $k\ge n/32$, which proves the second
inequality. If $C_{\max}\le Xn/32$, the first inequality even gives
$C_{\rm av}\ge s_X n/32$.

The argument also holds for expected costs under pointwise error
$\epsilon<1/2$ with a factor $1-2\epsilon$ on the right sides of the
two displayed conclusions. Use the same random tape for each pair.
Both answers are correct with probability at least $1-2\epsilon$,
and on each tape only pairs with both answers correct need be charged.

A nonuniform upper bound illustrates the role of color counts.
Given the full list of minority positions on $[0,N)$, test equality
to each in turn, returning the majority bit if all tests fail.
Each nonzero difference costs at most $n$ bits, so the maximum charge
is at most $n s_N$. This upper bound allows the list in the program
and says nothing about the cost of finding it.

## A linear bound from prime distances

Number the $N$ inputs in increasing order from $0$ to $N-1$. More generally,
the argument works for an arithmetic progression $a+hi$, $h>0$, because
a prime dividing $i-j$ still divides the actual input difference. Join
positions at odd prime distance $p$ by an edge of weight $\log_2 p$.
Let $W$ denote the total weight of edges whose endpoints differ in color.

### Prime counts used in the proof

Define
$$
H(N)=\sum_{p<N}\log_2 p,\qquad
R(m)=\sum_{p_1+p_2+p_3=m}\prod_{j=1}^3\log_2 p_j,
$$
with odd primes only and ordered triples, allowing repetitions.
We use $H(N)\le4N$ and $R(m)\ge m^2/4$ for every sufficiently large odd
$m$.

The first estimate is elementary. Every prime $u<p\le2u$ divides
$\binom{2u}{u}\le2^{2u}$. Sum over dyadic intervals through the first
power of two at least $N$.

For the second estimate, use Green and Tao,
[Linear equations in primes](https://doi.org/10.4007/annals.2010.171.1753),
*Annals of Mathematics* **171** (2010), 1753–1850.
[Corollary 1.7, equation (1.7) and the uniformity convention at the end of
Section 3](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf)
give the required unconditional result. Here are the specialization and
constants, so the proof does not rely on a mere existence theorem for
three-prime representations.

* Apply (1.7) to $x,y,m-x-y$ on $x,y\ge0$, $x+y\le m$, with scale $m$.
  The linear parts are pairwise independent and have joint image of
  codimension one. The normalized sizes are bounded absolutely. The
  archimedean factor is $m^2/2$. Varying the constant term $m$ is allowed
  by the stated uniformity.
* At a prime $p$, count nonzero $x,y$ modulo $p$ with $x+y\ne m$.
  The count is $(p-1)^2-(p-1)$ if $p\mid m$ and
  $(p-1)^2-(p-2)$ otherwise. Multiplying by $p/(p-1)^3$ gives
  $1-1/(p-1)^2$ and $1+1/(p-1)^3$ respectively. For odd $m$ the factor
  at 2 is 2. The product is at least
  $2\prod_{j\ge2}(1-1/j^2)=1$ by telescoping.
* The theorem uses the von Mangoldt function, with natural logarithms.
  Excluding 2 and proper prime powers loses
  $O(m^{3/2}\log^4 m)=o(m^2)$, since there are
  $O(\sqrt m\log m)$ such possible entries, at most $m$ choices for a
  second entry, and at most $(\log m)^3$ weight per triple. Changing
  prime weights to base-two logs only increases them. This proves the
  claimed eventual bound. No numerical onset is assumed.

### Counting paths and charging endpoints

1. Let the minority class have $s_0,s_1$ positions of even and odd
   index, with $s=s_0+s_1\le N/2$. There are at least
   $s\lfloor N/2\rfloor-2s_0s_1\ge s(N/4-1/2)$ pairs of different
   colors at odd distance. Count from the minority endpoint, so each such
   pair occurs once. Distances less than $N/16$ remove at most $sN/8$
   pairs. At least $sN/16$ remain for $N\ge8$.
2. Orient each remaining pair from left to right. Every representation
   of its distance $m$ by three odd primes gives a three-edge increasing
   path, entirely inside the interval. Its weight is the product of the
   edge weights. The path has at least one edge crossing between colors.
   For large enough $N$, all these $m$ exceed the threshold above, so
   the total path weight is at least
   $(sN/16)(N^2/1024)=sN^3/16384$.
3. For a fixed crossing edge and a fixed slot among the three, the other
   two prime steps determine the entire path, including its start. The
   weight through this edge in all slots is at most $3H(N)^2$ times its
   edge weight. Counting a path more than once only increases this upper
   bound. Consequently

   $$
   W\ge \frac{sN^3}{16384\cdot3H(N)^2}\ge \frac{sN}{786432}.
   $$

4. At each crossing edge, charge its weight to one endpoint where $p$
   divides $DE$. Under common control choose the minority endpoint,
   using $D$ alone. A given prime occurs on at most two incident edges
   at any position. The sum of the logs of distinct prime divisors of a
   nonzero integer is at most the log of its absolute value. Thus each
   input can receive at most $2C$ weight. In fact, it suffices to charge
   the binary length of each distinct operand once, since every charged
   prime divides at least one such operand. This version can count the
   cost of materializing the operands, provided constants used as
   operands are included too.

Hence $\sum C\ge W/2\ge sN/2^{21}$. Under shared control all these charges
land on $s$ inputs, giving the stated worst-case bound. For adaptive zero
tests the charges may land on any input, giving the average bound.

The same argument covers randomized programs with pointwise error at most
$\epsilon<1/2$ and valid operations on every execution. Couple two inputs
using the same random tape. Each opposite-color pair is correct at both
ends with probability at least $1-2\epsilon$. Apply the charging argument
only to those edges and take expectations, losing a factor $1-2\epsilon$.
The common-path version requires common control conditional on each tape.

## Implications for the fixed seed

**Canonical binary input.** Set $a=2^{n-1}\ge8$. The interval $[a,2a)$
contains a zero by [the color windows](Rule30/PrizeWindows.lean), and
$[a,4a)$ contains a one. Apply the zero window again at $2a$ to get a zero in $[2a,4a)$.
Thus at least one of the two consecutive binary lengths $n,n+1$ has
both colors (Lean theorem `mixed_blocks`). With a shared path at each length, the
worst-case cost is linear in the numerical index infinitely often, even
for separate programs at each length.

**Zero-test branches.** If the center is balanced as in Problem 2, both
colors have frequency tending to $1/2$ on canonical blocks $[a,2a)$,
by subtracting the prefix counts at $a$ from those at $2a$. Any eventual
period would also give both colors positive limiting frequency on these
blocks, since constant tails are excluded. Either hypothesis gives linear
average bit cost on every sufficiently large length for the zero-test
model. Thus an $o(t)$ algorithm in that model would force nonperiodicity
and failure of balance. It would also force the minority fraction on
each late binary length to tend to zero. This last statement alone allows
the minority color to vary with the length.

## Inspecting bits

The following two extensions concern padded $n$-bit indices
$0\le t<2^n$. Both allow sharing of arithmetic results. Order tests are excluded.
We specify separately when additional zero-test branches are allowed.

### Parity of computed registers

An arbitrary number of adaptive tests may ask whether an integer
register is even. Fix $1\le k\le14$. On each run, **before every parity
test**, suppose $2^k$ does not divide the product of divisors used so far.
In particular there is no restriction on divisions after the last parity
test. This is the execution-dependent condition `Guarded` in Lean.

First allow only parity tests. Every residue class modulo $2^k$ follows
one path. Indeed, at a supposed first different test, the register
difference would be odd, yet its product with the preceding divisor
product would be divisible by $2^k$. That would force $2^k$ to divide
the preceding divisor product.
See `Runs.parity_path` and `Runs.same_residue`.

For $n\ge15$, [the odd weight of the first 32,768 center samples](Rule30/PrizeHybrid.lean)
forces at least one such residue class to contain both colors. Otherwise
each contribution to that weight is a multiple of $2^{15-k}$. On the
entire class of length $2^{n-k}$ apply the shared-path result. This gives
linear worst-case cost in $2^n$ for fixed $k$. Limiting the divisor
product on the **whole** path in the same way would forbid different
outputs inside the class by the same-path lemma itself.

Now also allow arbitrary zero tests. Within a residue class a first
divergence must still be a zero test, so one endpoint pays for the full
lag by `Runs.guarded_different` and `Runs.guarded_crossing`. Write $s_r$
for the minority count within residue $r$. The average lower bound,
applied separately on each full class of length $2^{n-k}$, becomes
$2^{-21-k}\sum_r s_r$ over the padded range. For fixed $k$ this is
linear if a positive fraction of all inputs disagree with every
predictor that sees only the low $k$ bits. Global balance by itself
would not imply this stronger condition.

### Probing selected input bits

[The stronger subcube argument](PRIZE_PROBES.md) gives linear worst-case
cost for any fixed $q<15$ in this model and an approximation criterion
when zero tests are allowed too. Here is a shorter argument giving a
weaker exponent from the three-prime estimate alone. The lcm step
in this shorter proof charges divisors with multiplicity.

Now permit up to $q<15$ adaptive probes of individual input bits.
Their positions may depend on earlier answers. Arithmetic can be
interleaved, but no tests on computed registers are allowed. Each path
fixes at most $q$ bits. As in [the binary test bound](PRIZE_POLYNOMIAL.md),
some path contains oppositely colored $a<b<2^{15}$, because every path
meets this small cube in an even number of inputs.

For $n\ge15+q$, some run of consecutive unprobed positions among bits
$15,\ldots,n-1$ has length at least
$K=\lfloor(n-15-q)/(q+1)\rfloor$. If $K>0$ and its first position is
$r$, put $M=2^r$, $L=2^K$. The two progressions
$a+Mj$ and $b+Mj$, $0\le j<L$, follow that same path. At these positions
the original high bits are zero, so the additions do not affect any
probed bits. For the congruence argument, any writes of the probe
answers on this path may therefore be replaced by constants.

If either progression contains both colors, apply the prime-distance
argument along that progression. Otherwise every distance
$b-a+Mj$ divides $D(a)$. The following calculation shows that
their lcm is at least $2^{L-1}$.

* Divide the progression by $g=\gcd(b-a,M)$. The resulting initial
  term $u$ is coprime to the step $v=M/g\ge2$ since $0<b-a<M$.
* For a prime power $p^h$ dividing at least one of the terms, $p$ is
  coprime to $v$. The indices where it divides a term lie in one residue
  class modulo $p^h$. Beyond the first hit there are at most
  $\lfloor(L-1)/p^h\rfloor$ more.
* Summing over $h$ shows that the product of the $L$ terms divides their
  lcm times $(L-1)!$. But
  $\prod_{j=0}^{L-1}(u+vj)\ge v^{L-1}(L-1)!$, proving the claim.

In either case the worst-case charged length is $\Omega(2^K)$ for fixed
$q$ as $n$ grows. The stronger linear bound holds if the unprobed run
has length $n-O(1)$, for example when probes are confined to a fixed
number of high or low positions. Access to all input bits and general
binary operations remains outside both arguments.
