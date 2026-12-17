# A lower bound on memory for later decisions

Here is the exact test behind the [memory claim](README.md). It applies to any initial Peres triple and distance. Only the trailing tape varies. The proof asks how much information from one common prefix length a predictor needs to reproduce the physical results.

## The prediction task

Let $B=112m+9$ and $N=2L+4$. Take the first $N$ trailing digits from a word $x$ and all later digits from a continuation $y$. Give a predictor a summary $q(x)$, the whole continuation and the exact date. The summary function can be arbitrarily expensive. So can the decoder. Both may be tailored to the packet and the schedule, provided the same summary works for all continuations and all dates tested.

For a fixed $r\ge 0$ consider site $1+r$. Set

$$
C=B+N+r,\qquad K=2^h\ge C,\qquad
s_j=K+1-C+j,\qquad T_j=C+2s_j.
$$

At tick $C$, the last digit of the prefix reaches that site. At $T_j$ just $2s_j$ more digits lie in its past cone. Zero padding beyond that point cannot affect the answer. Every test therefore uses a finite tape on the same background. [The formal model](../../../Rule30/GridProductReader.lean) includes this padding and its light-cone proof.

**Claim.** Predicting this one raw cell for all $j=0,\ldots,L$ requires at least $L+1$ different summary values. Restricting the queries to any $n$ of these dates still requires at least $n$ values.

The power $K$ can be as large as desired. It fixes an entire window without inspecting the input. At $r=0$ the claim is about site 1. At $r=2$ the claim transfers to a decision made in the preceding row.

## Why a parity matrix measures memory

Build a matrix over the two-element field. Entry $(i,j)$ is an XOR of the physical bit at $T_j$ over all assignments to two groups of literal positions. Use a zero background for the unspecified trailing digits.

* For row $i$, put $d_i=2(L-i)+1$. Vary the pair $d_i,d_i+1$ and the next $i$ positions $d_i+3,d_i+5,\ldots,d_i+2i+1$. These all lie before $N$.
* For column $j$, vary the $s_j$ positions $N,N+2,\ldots,N+2s_j-2$. These all lie in the continuation.

If a predictor exists, fix a column and compute one bit per possible stored summary by taking its XOR over the indicated continuations. The resulting vector has length at most the number of summaries. To get any entry of that column, take the XOR of vector components selected by the row's prefixes. Each row uses the same selection for every column. Consequently an invertible $n$ by $n$ submatrix requires at least $n$ distinct summaries. The [rank proof](../../../Rule30/GridProductRank.lean) implements elimination directly, and [the split proof](../../../Rule30/GridProductSplit.lean) checks that the two groups of variables are disjoint.

## Why this matrix is triangular

Write $P(a,t)=\binom{t}{a}\bmod 2$. The exact entry is

$$
M_{ij}=P(i+s_j+1,T_j).
$$

To derive it, follow a cell in the frame moving right one site per tick. Rule 30 there has the form $z_i'=z_i\oplus(z_{i+1}\lor z_{i+2})$. Varying the initial adjacent pair gives the first Pascal column at the cell immediately to its west. Adding each of the alternate positions integrates that difference once more in time. The [response recurrence](../../../Rule30/GridProductFamily.lean) extends the [temporal sums](../../../Rule30/TransitIntegrals.lean) to these families. The [Pascal clock](../../../Rule30/TransitTimeBits.lean) and [period lemma](../../../Rule30/TransitSignature.lean) supply the modular identity used below.

Now $T_j=K+(j+s_j+1)$. Both $i+s_j+1$ and $j+s_j+1$ are below $K$. At these orders the Pascal entries repeat after $K$ ticks. Hence

$$
M_{ij}=P(i+s_j+1,j+s_j+1).
$$

This is one on the diagonal and zero when $i>j$. The entire matrix and any matching subset of rows and columns are invertible. See [the capacity theorem](../../../Rule30/GridProductCapacity.lean).

## The physical use of the remembered information

Set $r=2$. At tick $T_j-1$, a low at site 3 on the following tick means the [address](GATES.md) is one. Thus predicting the address takes at least as many summaries as the raw bit. A predictor of `keep` also predicts the address. Query it on the same continuation twice, flipping the second fresh digit in the second query. The prefix summary is unchanged and the XOR of answers is the address. See [the reduction](../../../Rule30/GridProductEnable.lean).

To stay on the original three-tick pipeline choose $L=3D+2$. Then $N=6D+8$. Write $v=K+1-C$ and choose the least $u\ge 0$ for which $v+u$ is a multiple of three. Use just $j=u,u+3,\ldots,u+3D$. The corresponding decisions occur at ticks $B+3a$ with operation numbers

$$
a_i=2D+3+2\lceil v/3\rceil+2i,\qquad 0\le i\le D.
$$

[The pipeline theorem](../../../Rule30/GridProductPipeline.lean) applies the submatrix bound to these $D+1$ operations. Every gate in the chain uses the preceding output as its current bit. The tested `keep` decides if reversing that bit in isolation would change the next output.

For $m=0$, $D=2$ and $K=32$, the test uses $j=1,4,7$. The [replay](grid_product.py) gives the same matrix for the address and for the XOR of the two `keep` evaluations.

```text
1 1 0
0 1 0
0 0 1
```

The matrix calculation is an external proof technique. No XOR across runs is required in the physical installation. Each individual tape produces a sequence of operations by ordinary Rule 30.
