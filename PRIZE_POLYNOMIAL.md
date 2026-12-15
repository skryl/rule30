# Arithmetic formulas and binary tests for the Rule 30 center

[Prize Problem 3](https://rule30prize.org/#problem3) asks how much work it takes
to compute one center bit. Let $c(t)$ be the bit at the origin at tick $t$ from
one black cell. We include $c(0)=1$ and use **$N$ samples**, at indices
$0,\ldots,N-1$.

**A binary test can help choose the formula.** For $N=2^n$ with $n\ge15$,
allow up to $q\le14$ adaptive queries. Each query can ask for the parity
of any subset of the $n$ input bits. At some leaf, an exact rational
formula for the remaining computation needs at least $N/2^{q+1}$ copies
of its numerical input. This [Lean result](Rule30/PrizeHybrid.lean)
also permits tests of higher binary degree under the same total budget.
It gives a tradeoff for this model. Unrestricted algorithms can inspect all
$n$ bits and use other operations.

## Scalar formulas

Consider a formula that receives the **numerical value** of $t$ as a single
variable. It may use arbitrary constants, addition, subtraction and multiplication.
A different formula is allowed for each $N$. It must give the specified accuracy
at **every integer index** in the prefix. No condition is imposed between indices.

| Requirement | Lower bound on degree | Justification |
| --- | --- | --- |
| Exact, $N\ge3$ | Number of occurrences of the more common bit, at least $N/2$ | Root count, formalized for integer numerators in [Lean](Rule30/PrizePolynomial.lean) |
| Absolute error $\le1/3$, $N\ge32$ | $2\lfloor N/80\rfloor+3>N/40$ | Lean interior change and the interpolation proof below |

A formula tree of degree $d$ must have at least $d$ occurrences of $t$.
Thus both requirements force linear tree size. Horner evaluation of the
degree-at-most-$N-1$ interpolant shows that linear size suffices if arbitrary
constants depending on the prefix are free.

For **exact** formulas, the linear size bound also survives arbitrary
division wherever the expression is defined. See the fraction proof below.
The approximation bound here only concerns polynomials.

Shared polynomial circuits can reuse a product. With binary multiplication gates,
multiplicative depth $h$ bounds the degree by $2^h$, so this argument gives
a logarithmic depth bound there. The input convention matters. An algorithm
with access to the binary digits of $t$ can extract a bit or branch. Neither
operation is included here. Even the parity of $t$ would be expensive in this
scalar formula model. **The general random-access problem remains open.**

## Exact arithmetic and the Lean proof

If a polynomial $P$ takes two distinct values $a,b$ on the prefix, then
$P-a$ and $P-b$ are both nonzero polynomials. Their respective root counts
give the two frequency bounds. The first three center samples are $110$,
so both values occur. This argument works over the reals.

[PrizePolynomial.lean](Rule30/PrizePolynomial.lean) uses only the Lean
standard library. In the namespace `Rule30.PrizePolynomial`, `DegreeLE`
expresses the factorization of $P(t)-P(u)$ by $t-u$ with a degree drop.
`DegreeLE.frequency` applies it once per matching sample.
`Formula.lower` proves $N\le2L$ and $N\le 2^{h+1}$ for a formula with
$L$ time leaves and multiplication depth $h$.

The formal syntax uses integer constants, sums and products, and permits any
two distinct integer output labels. Rational coefficients are covered by
clearing denominators. For a rational formula, track an integer numerator
and a positive constant denominator at each node. At a sum, multiply the
two numerators by the opposite denominators and add. At a product, multiply
the numerators. Negation uses the constant $-1$. This conversion preserves
the number of time leaves. To bound depth for the original rational circuit,
use its degree directly, since the final constant denominator has no effect
on degree.

**Exact division.** The Lean theorem `Fraction.lower` allows the time
variable in denominators. Write each subexpression as $P/Q$. A reciprocal
swaps the polynomials. Addition by cross multiplication and multiplication
of fractions keep the degrees of both resulting polynomials at most the sum
of the two children’s time-leaf counts. At the root, $Q$ must be nonzero at
every sample. Each zero of the trace is a root of $P$, and each one is a
root of $P-Q$. Both polynomials are nonzero since both colors occur.
Consequently at least $N/2$ time leaves are required. This establishes a
formula-tree lower bound even when division is available at unit cost.

For an additional exact **polynomial** bound, let $p\ge3$ be prime with $p\le N$.
Every real polynomial matching $c$ on the prefix has degree at least $p-1$.
Otherwise its $(p-1)$st forward difference at zero would vanish, giving

$$
0=\sum_{j=0}^{p-1}(-1)^{p-1-j}\binom{p-1}{j} c(j).
$$

The coefficients are all $1$ modulo $p$, since
$\binom{p-1}{j}\equiv(-1)^j\pmod p$. The sum then counts the ones modulo
$p$, impossible because both colors occur. This prime bound is a paper
argument. The Lean proof above uses root counting.

## Exact formulas after adaptive binary tests

Let the input be $n$ bits, including any leading zeros, representing one
index $0\le t<2^n$. A decision tree can inspect these bits, then choose
a rational formula in the scalar value of $t$. The tree and all formulas
may depend on $n$. The choice of each test can depend on earlier answers.
The formula must be correct only where the path selects it.

Charge each test its degree in the multilinear polynomial representation
over $\mathbb F_2$. An individual bit, any XOR of bits and the complement
of any such XOR cost at most one. Let $q$ bound the sum of test degrees
on every path, and $D$ bound the number of time leaves in every terminal
formula. In [PrizeHybrid.lean](Rule30/PrizeHybrid.lean),
`Rule30.PrizeHybrid.center_bound` proves

$$
n\ge15,\quad q<15\qquad\Longrightarrow\qquad
2^{n-q}\le 2D.
$$

Here is the proof.

1. **Track an odd number of ones.** The XOR of all 32,768 center outputs
   at ticks $0,\ldots,32767$ is one. The theorem `odd_center` checks this
   by folding equal halves of the packed orbit from `PrizeSuffix`.
   In this 15-bit subcube, start at the root and repeatedly select a child
   containing an odd number of those positive outputs.
2. **Force two colors.** The indicator of a path is the product of its
   test literals. Its binary degree is at most $q$, even for adaptive
   tests. Restricting the high bits to zero preserves this bound.
   A polynomial of degree less than 15 on 15 bits has even weight, because
   each monomial omits a variable. Thus the selected leaf contains an even
   number of indices there and an odd number of positive labels. It must
   contain at least one negative label too.
3. **Bound the size of the leaf.** A nonzero indicator of degree $q$ or
   less selects at least $2^{n-q}$ indices on the full cube. This is the
   Reed–Muller minimum-weight bound, proved here in `BitDegree.minimum`.
   For the induction, split on the high bit. If the two halves agree,
   the weight doubles. If they differ, their XOR has degree at most
   $q-1$ and its weight is at most their combined weight.
4. **Count roots on just those indices.** The selected formula $P/Q$
   sees both labels. Its zeros are roots of $P$ and its ones are roots
   of $P-Q$. Neither polynomial vanishes identically. Each has degree at
   most $D$, so the leaf contains at most $2D$ indices.

**A general threshold.** The theorem `small_iff` gives a stronger
alternative for arbitrary binary outputs $f$. If $2D<2^{n-q}$, the model
can compute $f$ exactly if and only if the binary degree of $f$ is at
most $q$. Every reachable terminal formula must give a constant answer on
its leaf, by steps 3 and 4. The result is then the XOR of the path
indicators of the positive leaves, of degree at most $q$. Conversely, a
single test of $f$ itself suffices when its degree fits the budget. This
model charges a test by degree alone, with no limit on its description
length. The proof does not assert that all low-degree tests are cheap to
evaluate in an ordinary machine model.

The general theorem `hybrid_bound` works for any output with odd weight
on an initial $r$-bit subcube and any $q<r\le n$. The center certificate
fixes $r=15$. It gives no restriction once this budget is exhausted.
The interior-change argument below is separate and does not assume an
odd-weight prefix.

## Bounded-error arithmetic

The Rule 30 input is the following kernel-checked fact.

**Interior change.** For $N\ge32$, there is some $t$ with
$N\le5t$, $5(t+1)<4N$ and $c(t)\ne c(t+1)$.
The theorem `interior_change` applies [the two color windows](Rule30/PrizeWindows.lean)
at $\lfloor N/4\rfloor$. Both colors occur before $4N/5$, hence some
adjacent samples there differ. This argument does not assume balance or
nonperiodicity.

Here is a direct interpolation proof of the remaining claim, outside Lean.
Suppose $|P(j)-c(j)|\le1/3$ at the $N$ sample indices. Center coordinates
on the transition and double the spacing by defining

$$
Q(z)=P\left(t+\frac{1+z}{2}\right),\qquad m=\lfloor N/80\rfloor,
\qquad A=\{1,9\}\cup\{a_i=32i-1:1\le i\le m\}.
$$

Use both signs of every node in $A$. All evaluation indices are integers
in the prefix. The pair $\pm9$ uses $t-4,t+5$. Pair $\pm a_i$ uses
$t+1-16i,t+16i$, and $16m\le N/5$. Thus

$$
|Q(1)-Q(-1)|\ge 1/3,
\qquad |Q(a)-Q(-a)|\le5/3\quad(a\in A).
$$

If $\deg P<2m+3$, the coefficient of $z^{2m+3}$ in the Lagrange interpolant
on these $2m+4$ distinct nodes vanishes. Write
$w_a=1/(2a\prod_{b\in A\setminus\{a\}}(a^2-b^2))$.
The coefficients for opposite nodes have opposite signs, so

$$
0=\sum_{a\in A} w_a\big(Q(a)-Q(-a)\big).
$$

We show that the central pair dominates. For $a>1$ let
$R_a=|w_a/w_1|$. Cancelling the mutual factor gives

$$
R_a=\frac1a\prod_{b\in A\setminus\{1,a\}}\frac{b^2-1}{|b^2-a^2|}.
$$

* For $a=9$, each factor is $1+80/(a_i^2-81)\le1+1/(11i^2)$,
  since $a_i\ge31i$. The positive increments sum to at most $2/11$,
  using $1/i^2\le1/(i(i-1))$ for $i\ge2$. For nonnegative $u_i$
  with $\sum u_i<1$, $\prod(1+u_i)\le1/(1-\sum u_i)$, by multiplying
  $(1+u_i)^{-1}\ge1-u_i$ and using induction. Hence $R_9\le11/81$.
* For $a=a_i$, each factor from another outer pair $j\ne i$ satisfies

  $$
  \frac{a_j^2-1}{|a_j^2-a_i^2|}
  =\frac{j(16j-1)}{|j-i|(16(j+i)-1)}
  \le\frac{j^2}{|j-i|(j+i)}.
  $$

  Multiplying the last expression over $1\le j\le m$, $j\ne i$, gives
  $2(m!)^2/((m-i)!(m+i)!)\le2$. The remaining factor comes from $9$,
  so $R_{a_i}\le160/(a_i(a_i^2-81))\le1/(160i^2)$.

Therefore $\sum_{a>1}R_a\le11/81+1/80<1/5$. The vanishing coefficient
would imply $1/3\le(5/3)\sum_{a>1}R_a<1/3$. This contradiction proves
the claimed degree bound.

## Piecewise formulas and comparisons

A formula can instead select a polynomial using comparisons of the
numerical index with cut points. Suppose the prefix has at most $B$
breaks between consecutive indices. On each contiguous piece let the
output be a real polynomial of degree at most $d$ that approximates
$c$ with pointwise error at most $1/3$. For $N\ge256\cdot4^B$,

$$
d > \frac{N}{256\cdot4^B}.
$$

This paper corollary allows the break locations and polynomials to change
with $N$. It applies to an adaptive tree with at most $B$ distinct cuts
across **all** nodes. Requiring at most $b$ comparisons on each path
instead gives $B\le2^b-1$.

Set $s=\lfloor N/(32\cdot4^B)\rfloor\ge8$. Consider the $B+1$
disjoint half-open integer intervals

$$
[8u,32u),\qquad u=4^j s,\quad j=0,\ldots,B.
$$

The last upper endpoint is at most $N$. A break between two members of
one interval cannot lie inside another. A break at the common boundary
of adjacent intervals cuts neither interior. At least one interval is
contained in a single polynomial piece.

Apply the two color windows at $9u$. Both colors appear at indices in
$[9u,144u/5)$, so consecutive values differ at some $t,t+1$ there.
The same interpolation nodes fit with $m=\lfloor u/16\rfloor$.
Indeed $t-4\ge8u$ and $t+5<32u$ since $u\ge8$. For $1\le i\le m$,
the other endpoints satisfy $t+1-16i\ge8u$ and $t+16i<32u$.
The proof above yields

$$
d\ge2\lfloor u/16\rfloor+3 > u/8+1
\ge s/8+1 > N/(256\cdot4^B).
$$

Thus for a fixed number of breaks the largest polynomial formula still
needs linearly many time leaves. For exact rational formulas in place of
the polynomial approximants, the same unbroken interval contains $24u$
indices and both colors. Counting roots gives at least $12u$ time leaves.
This comparison model and the binary tests above are separate restrictions.

## Independent check using approximate degree

[Paturi's theorem](https://doi.org/10.1145/129712.129758) also gives the
asymptotic lower bound. See the error convention and Theorem 3.3 in
[Beals, Buhrman, Cleve, Mosca and de Wolf](https://arxiv.org/abs/quant-ph/9802049).
For the symmetric Boolean function $F(x)=c(|x|)$ on $M=N-1$ bits, set

$$
\Gamma(F)=\min_{0\le k<M,\ c(k)\ne c(k+1)}|2k-M+1|.
$$

Its real approximate degree at pointwise error $1/3$ is
$\Theta(\sqrt{M(M-\Gamma(F))})$. The interior change gives
$M-\Gamma(F)=\Omega(N)$. Substituting $t=\sum_i x_i$ into an approximating
scalar polynomial produces an approximant to $F$ of at most the same
degree, including after multilinearization. This proves the scalar
$\Omega(N)$ bound. The substitution is a proof device. It gives no such
bound for polynomials in the $\lceil\log_2 N\rceil$ individual input bits.
