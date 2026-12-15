# Predicting the Rule 30 center from binary and ternary digits

Let $c(t)$ be the bit at the origin after $t$ steps from one black cell
at the origin. For a prefix $0\le t<N$, give one predictor the binary
digits of $t$ and another its ternary digits. The predictors can be
chosen separately for each $N$. Each is a deterministic decision tree
which can request any one digit at a time, choosing the next position from
the previous answers. Both must be correct on every index in the prefix.

Write $b,d$ for their respective worst-case depths and put
$P=(b+1)(d+1)$.

| Information given to the trees | Necessary bound | Proof |
| --- | --- | --- |
| Fixed widths, padded with leading zeros | $N<2^{5P}$ | [Lean](Rule30/PrizeRadix.lean) |
| Canonical strings with the input length available for free | $N<2^{10+8P}$ | Paper, Section 4 |

In particular, one of the two depths must be at least
$\sqrt{(\log_2 N-10)/8}-1$ for $N\ge1024$, even with free lengths.
If one stays bounded, the other must grow at least logarithmically in $N$.
The larger depth can depend on $N$. This gives a tradeoff between two
input encodings and leaves the asymptotic cost in binary alone open.
It does not give a linear running-time bound for [Problem 3](PRIZES.md#3-prediction-cost).

Digits are indexed from the units position. A tree with free length
can equivalently number them from the leading digit. Zero is written
as `0`. Any positions beyond the known width have fixed answers.
For padded strings the tree knows the common width, which can be any
width sufficient for the prefix. In the free-length model the tree
itself may depend on the individual input length.

The first bound uses only $c(0)=1$ and $c(2)=0$. For the second we use
the [Rule 30 window theorem](Rule30/PrizeWindows.lean), which guarantees
both colors in $[s,4s)$ whenever $s\ge8$. The arguments below use
half-open intervals of integers.

The formal proof in `Rule30.PrizeRadix` defines the tree predicate
`Query` and its prefix correctness requirement `Computes`.
`center_bound` specializes `product_bound` to the Rule 30 center.
The key finite-sum argument is `lift`, applied in `slide` to derive
`period`.

## 1. A sum that vanishes on aligned blocks

Use $p=2$ or $3$, with depth $h=b$ or $d$ respectively. Set $A=p^{h+1}$.
Give the individual digits weights $(1,-1)$ for binary and $(1,1,-2)$
for ternary. For $0\le v<A$, let $w(v)$ be the product of the weights of
its $h+1$ digits, padding with zeros.

Whenever $u$ is a multiple of $A$ and $[u,u+A)$ is in the prefix, we have

$$
F(u)=\sum_{v=0}^{A-1}w(v)c(u+v)=0
$$

in the padded model. With free lengths this holds for every such $u>0$,
since a positive aligned block has a fixed nonzero high part and
therefore a common length. On each path to a leaf at least one of the
$h+1$ low digits is unqueried. Varying that digit preserves the path,
and its weights sum to zero.

The Lean proof `aligned` uses another integer weight with the same
properties. Give $v$ weight $1-p$ if its digit sum is divisible by
$p$, and $1$ otherwise. For each fixed choice of all other digits,
exactly one value of the unqueried digit gets weight $1-p$.

We will extend this identity to **every** window of width $A$ within
particular intervals. Then $c$ has period $A$ there. Indeed, each
$w(v)$ is $1$ modulo $p$. Subtracting the equalities for starts $u$
and $u+1$ gives $c(u+A)\equiv c(u)\pmod p$. The two binary labels
must be equal.

## 2. How to remove alignment using the other tree

Write $q$ for the other radix and $e$ for its depth. Let $R=q^r$ be a
block length at least $A$, and fix $0\le x\le R-A$. Consider the sum

$$
G(y)=F(Ry+x).
$$

Take $\ell$ with $q^\ell\ge A$ and put $Q=q^{(2e+1)\ell}$. Fix the
digits of $y$ above its low $2e+1$ groups of $\ell$ digits each.
Suppose every resulting block $[Ry,R(y+1))$ lies in the prefix.
With free lengths, also require the fixed high part of $y$ to be
nonzero. This ensures a common base-$q$ length and $Ry+x>0$.

**Claim.** Under these conditions $G(y)=0$ for every choice of the groups.

Fix any target $y_*$ in the group of $Q$ possible values. In each
group of digits, select exactly one representative for each residue
modulo $A$, including the value used by $y_*$. This is possible because
$q^\ell\ge A$. Sample the groups independently and uniformly from their
chosen representatives.

The condition $Ry+x\equiv0\pmod A$ is one linear congruence in the
chosen residues. Every coefficient is a power of $q$, hence invertible
modulo $A$. For any assignment of all but one group, there is exactly
one completing residue. Consequently, conditioning on alignment
preserves the distribution of any set of at most $2e$ groups.

For fixed $v$, the low $r$ digits of $Ry+x+v$ are fixed, since
$0\le x+v<R$. The indicator of each path in the base-$q$ tree therefore
depends on at most $e$ groups. Summing the indicators of leaves labeled
one gives $c(Ry+x+v)$. Thus $G$ is an integer linear combination of
functions depending on at most $e$ groups each. When we expand $G^2$,
each term depends on at most $2e$ groups. Its average is unchanged by
conditioning on alignment. It follows that

$$
\mathbb E[G^2]=\mathbb E[G^2\mid Ry+x\equiv0\pmod A]=0.
$$

The last equality uses the aligned sum in Section 1. The square is
nonnegative and $y_*$ has positive probability, so $G(y_*)=0$.
This proves the claim. Applying it to every allowed $x$ gives period
$A$ throughout the target block.

## 3. Padded input

Put $B=2^{b+1}$ and $C=3^{d+1}$. Two periods $B,C$ on an interval of
length at least $BC$ force constancy there. In any $BC$ consecutive
positions, every pair of residues modulo $B,C$ occurs by the Chinese
remainder theorem. A function depending only on either residue must
therefore be constant. The same holds throughout the interval by
periodicity.

Suppose $N\ge2^{5P}$. We use Section 2 twice, both times with target
$y_*=0$ and zero high part. The parameters are

| Period $A$ | Other radix $q$ | Depth $e$ | Low digit count $r$ | Group size $\ell$ |
| --- | ---: | ---: | ---: | ---: |
| $B$ | $3$ | $d$ | $b+d+2$ | $b+1$ |
| $C$ | $2$ | $b$ | $b+1+2(d+1)$ | $2(d+1)$ |

Both low blocks have length $q^r\ge BC$. To vary all groups, the
first row requires $r+(2e+1)\ell=2P+d+1\le3P$ trits. The second
requires $4P+b+1\le5P$ bits. Both ranges fit, since $3^3<2^5$.
The first $BC$ labels would be constant, contradicting $c(0)\ne c(2)$.

## 4. Free input length

Here we work far enough from zero to keep the leading digits fixed
while varying the groups. Set $M=2^{4P}$, let $S=16M$, and let $R$ be
the smallest power of three at least $S$. Write $L=RS$. Then

$$
16M=S\le R<3S,\qquad L<2^{10+8P}.
$$

Suppose $N\ge L$. Retain the group sizes in the previous table, now
using low block lengths $R$ and $S$ respectively. Both group ranges
fit within $M$, since

$$
3^{(2d+1)(b+1)}\le3^{2P}\le M,\qquad
2^{2(2b+1)(d+1)}\le M.
$$

Consider a complete $R$- or $S$-block inside $[L/16,15L/16)$, aligned
to its own length. Its block index $y_*$ is at least $M$, so a nonzero
high part remains fixed. Changing the groups shifts the block by less
than $L/16$, keeping it in the prefix. Section 2 now gives period $B$
on each such $R$-block and period $C$ on each such $S$-block.

Every block of either type meeting $[L/8,L/2)$ is constant. To see
this, take the opposite type of block containing its midpoint (rounded
down). Both lie in $[L/16,15L/16)$, since together they reach at most
$2R\le L/16$ beyond a point of the central interval. Their overlap
contains at least $BC$ positions. Indeed both lengths are at least
$16M\ge16BC$, and the second block extends at least $BC$ positions to
one side of the midpoint. The two periods force constancy on the
overlap, which covers every residue of the first block's period.

Any two successive positions in $[L/8,L/2)$ share a block of at least
one type. A simultaneous boundary would be a positive common multiple
of $R$ and $S$ below $RS$, impossible because the lengths are coprime.
Hence the entire interval is constant. Taking $s=L/8$ contradicts
`Rule30.Center.Windows.window`, completing the proof.
