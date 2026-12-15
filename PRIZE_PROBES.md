# Exact integer programs with adaptive input probes

This is a paper proof for [Problem 3](https://rule30prize.org/#problem3).
It extends the [exact integer register model](PRIZE_DIVISORS.md).
It does not give a time lower bound for unrestricted binary machines.

Let $N=2^n$. Give the program the numerical value of the padded $n$-bit
index $t\in[0,N)$, plus the ability to read at most $q$ individual bits
of that index on each execution. Here $q$ is fixed. Bit positions are
specified by instructions. Control may adapt to earlier test answers.
The program may store an answer and use it in subsequent arithmetic.
In both deterministic results it must terminate on all inputs, with
valid operations, and return the correct bit.

Let $C(t)$ charge the lengths of exact divisors and nonzero operands
of equality-to-zero tests, as in the register model. All other operations,
including bit probes, can be free. The bounds below even hold when each
distinct charged operand is paid for just once per execution.

**Results.** Write $d_q(f)$ for the smallest number of disagreements
between the desired output $f$ and an ordinary depth-at-most-$q$ decision
tree reading individual input bits. Such a tree has constant bit labels
at its leaves. For every fixed $q$, the following hold for all sufficiently
large $n$, uniformly over output functions and programs.

1. **Only the bit probes control execution.** Either $d_q(f)=0$ or
   $\max_t C(t)\ge N/2^{5q+25}$.
2. **Arbitrary zero tests interleaved with probes.** For a constant
   $K_q$ specified below,
   $d_q(f)\le K_q\sum_t C(t)/N$. In particular a program of average cost
   $o(N)$ would imply agreement with a depth-$q$ tree on all but $o(N)$
   inputs.

For the Rule 30 center, $d_q(f)>0$ when $n\ge15$ and $q<15$. Indeed the
[Lean certificate](Rule30/PrizeHybrid.lean) proves odd weight on the first
$2^{15}$ inputs. Each leaf of a depth-$q$ tree meets this small cube in
an even number of points, since at least one of its 15 low bits is free
whenever the intersection is nonempty. Hence result 1 gives a **linear
worst-case charged bit count in $2^n$**, even for adaptive probes of
arbitrary positions and intermediate results reused without limit.
This improves the exponent in the simpler [consecutive free bits
argument](PRIZE_DIVISORS.md#probing-selected-input-bits).

Odd weight alone gives no linear lower bound on $d_q(f)$, which would
be needed to use result 2 at the same scale. For canonical $n$-bit inputs
the same general results apply to the $n-1$ variable bits, with $N=2^{n-1}$
and input $N+t$. The small-cube witness above concerns padded inputs only.

## Expansion inside a binary subcube

Fix a nonempty subcube $P$ obtained by prescribing at most $q$ input
bits. Let $k$ be its least free position, counted from zero, so $k\le q$
when $n>q$. Write $t=b+2^k z$ with $b$ the fixed low bits and
$0\le z<L=2^{n-k}$. Identify $P$ with its set of $z$ values. Now bit zero
is free, at most $q$ other bits are fixed, and
$|P|\ge\rho L$ and $|P|\ge\rho N$, where $\rho=2^{-q}$.

Join $x,y\in P$ when $|x-y|=p$ is an odd prime. Give this edge weight
$\log p$ using **natural** logarithms. Its prime divides the difference
of the actual inputs. We prove that for any coloring of $P$ in two
colors, with minority size $s$, the crossing edges have total weight

$$
W_{\rm cut}\ \ge\ \tau s |P|,\qquad \tau=\rho^4/2^{24}.
$$

The constants will be independent of the fixed positions. The main
ingredient, proved below, is that for **each** $x,y\in P$ of opposite
parity, the total weight of five-step walks inside $P$ from $x$ to $y$
is at least $\rho^4 L^4/64$. A walk has the product of its edge weights.
Steps may have either sign and visits may repeat.

To see the cut bound, let $s_0,s_1$ count the two parities in the
minority. Each parity occupies exactly half of $P$. The number of
opposite-color, opposite-parity pairs, oriented from the minority,
is $s|P|/2-2s_0s_1\ge s|P|/4$. Every such walk crosses the cut. Fixing
one crossing edge, its orientation, its slot, and four other signed
steps determines the walk. The sum of the weights of available signed
steps is at most $8L$ by the [elementary binomial bound](PRIZE_DIVISORS.md#prime-counts-used-in-the-proof).
Thus

$$
\frac{s|P|}{4}\frac{\rho^4 L^4}{64}
\ \le\ 10(8L)^4 W_{\rm cut}.
$$

This gives the stated $\tau$ since $256\cdot10\cdot8^4<2^{24}$.

## From expansion to cost

The register congruence remains valid until a first different test.
Whenever two executions have the same input-probe answers up to a
given instruction, writes of those answers along their shared path
can be replaced by integer constants.

For result 1, probe paths partition the cube into subcubes. If all
leaves had constant output we would have $d_q(f)=0$. Otherwise choose
one nonconstant leaf $P$. Each crossing prime divides the product of
divisors on the minority endpoint by the
[same-path invariant](Rule30/PrizeDivisors.lean). At any one input a
prime occurs on at most two incident edges. Natural logs are no larger
than base-two logs, and the sum of logs of the distinct primes dividing
a nonzero integer is at most the log of its magnitude. So a vertex
receives at most $2C(t)$ weight. This also explains why paying once per
distinct operand suffices. Some minority input therefore costs at least
$\tau|P|/2\ge N/2^{5q+25}$.

For result 2 we construct the approximating ordinary tree. At each
node let $P$ be the subcube specified by its preceding probes.
Some inputs $B\subseteq P$ have already been discarded. On all other
inputs in $P$, the actual program has followed the same control history
so far. Advance each such execution to its next probe or return.
Label it by the intervening zero-test transcript and the next probe
position or returned bit. The transcript, together with the previous
history, determines the next instruction.

An edge between two different labels on retained inputs must be paid
at one endpoint. If zero-test transcripts first diverge, use the
[first-difference invariant](Rule30/PrizeDivisors.lean) at that test.
If the transcripts agree, the only possible different labels are
different returned bits on one path. Both arguments charge a prime
dividing a divisor or nonzero tested operand on the paying execution.
No congruence is presumed after a divergent bit probe.

Extend the most frequent retained label to $B$. If there are no retained
inputs, terminate this node arbitrarily. Let $e$ be the number of retained
inputs with a different label. Sum the cut bound over all labels versus
their complements. Every edge between labels is counted twice. The
sum of minority sizes is at least $e$ since each label other than a
largest one has size at most $|P|/2$. Edges incident to $B$ have
total weight at most $8N|B|$. Consequently

$$
\frac{\tau |P| e}{2}
\ \le\ 2\sum_{t\in P}C(t)+8N|B|,
\qquad
e\ \le\ \frac{4\sum_{t\in P} C(t)}{\tau\rho N}
          +\frac{16|B|}{\tau\rho}.
$$

Discard these $e$ exceptions. Follow the chosen label in the tree,
either returning its bit or branching on its probe. Within each child,
the surviving control histories still agree. Repeated probes simply
leave one child empty. After $q$ probes, no surviving input can request
another probe.

The live nodes at a given level are disjoint. With $b_0=0$, the number
already discarded after each of the $q+1$ levels thus satisfies

$$
b_{j+1}\le(1+16/(\tau\rho))b_j+
             \frac{4}{\tau\rho N}\sum_t C(t).
$$

Every remaining input is correct. Summing the geometric series gives
result 2 with $K_q=((1+16/(\tau\rho))^{q+1}-1)/4$.

The latter argument also allows randomness. For each fixed tape on
which all runs terminate with bit outputs and valid operations, apply
the construction to the function actually produced. The triangle
inequality for disagreement counts and expectation give

$$
d_q(f)\le \epsilon N + K_q\,\mathbb E\!\left[\sum_t C(t)\right]/N
$$

if the program's average error probability under a uniform input is at
most $\epsilon$. This conclusion assumes valid terminating runs almost
surely on every input.

## Five-step walks through prescribed binary digits

We prove the walk estimate used above. The external input is Green and Tao,
[Linear equations in primes](https://doi.org/10.4007/annals.2010.171.1753),
*Annals of Mathematics* **171** (2010), 1753–1850.
[Corollary 1.7 on p. 1763](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf)
gives the unconditional asymptotic (1.7) on p. 1757 for the linear
systems used here. We first derive a Fourier estimate with a periodic
comparison function, then impose the binary digits by continuous weights.
All limits in $L$ are taken with $q$ fixed.

### A fourth moment calculation

Let $w\ge2$, $W=\prod_{p\le w}p$, with all primes in this product.
For integer $d$ with $|d|<L$, put

$$
f_*(d)=
\begin{cases}\log p& |d|=p \text{ an odd prime},\\
0&\text{otherwise},\end{cases}
\qquad
g(d)=\frac{W}{\varphi(W)}\,1_{\gcd(d,W)=1}.
$$

Set both functions to zero outside this interval. Use the Fourier sums
$A(\alpha)=\sum_d a(d)e^{2\pi i d\alpha}$ for $a=f_*,g$, writing
$F_*,G$ respectively. Norms are on the unit circle with total mass one.
We need

$$
\lim_{w\to\infty}\limsup_{L\to\infty}
L^{-3/4}\|F_*-G\|_4=0 .
$$

For each fixed $w$, the limsups of the individual fourth norms divided by
$L^{3/4}$ and supremum norms divided by $L$ are bounded by absolute
constants independent of $w$. The supremum estimates follow from the
binomial bound and from the mean one of the periodic weight on a full
period.

By Fourier orthogonality the fourth power of the fourth norm equals
the weighted count with $d_1+d_2=d_3+d_4$. Use independent variables $d_1,d_2,d_3$
and $d_4=d_1+d_2-d_3$. Let $V$ be the volume where all four forms have
absolute value at most one. Denote by $M_S$ the count with $f_*$ on
slots in $S\subseteq\{1,2,3,4\}$ and $g$ on the others. We claim

$$
M_S=VL^3\left(\prod_{p\le w}\beta_p\right)
\begin{cases}
\prod_{p>w}\beta_p & |S|=4,\\
1 & |S|<4
\end{cases}
+o_w(L^3),\qquad
\beta_p=1+\frac{1}{(p-1)^3}.
$$

Here are the details of the application.

* Split the region into the finitely many sign choices for the four
  forms, taking the positive sign-adjusted forms on each convex region.
  Hyperplanes where a form vanishes or reaches an endpoint contribute
  at most $O_w(L^2\log^4 L)$. Replacing prime logs by von Mangoldt
  weights changes the answer by $O_w(L^{5/2}\log^5 L)=o_w(L^3)$.
  Each excluded value, either 2 or a proper prime power, fixes one
  form, leaving at most $O(L^2)$ choices. There are at most
  $O(\sqrt L\log L)$ excluded values.
* Split the three independent variables into residues modulo $W$.
  Substitution $d_i=Wu_i+r_i$ makes $g$ constant on each sign region
  and residue choice. For the slots in $S$, the affine forms have
  pairwise independent linear parts. Any three are independent, so
  their joint image has codimension at most one. The convex regions
  lie in a box of scale $O(L)$ in the $u_i$, and form coefficients
  are bounded in terms of the fixed $w$. Corollary 1.7 therefore applies.
  For $S$ empty, ordinary lattice counting suffices. The volume after
  substitution acquires a factor $W^{-3}$, so summing residues averages
  their local contributions.
* For $p\mid W$, the local factor for a prime slot is
  $p/(p-1)$ if its form is nonzero modulo $p$ and zero otherwise.
  A $g$ slot carries exactly the same factors by its definition.
  Averaging the residues thus gives the full four-slot factor for
  every such prime. For $p>w$, the substitution is invertible modulo
  $p$. Any proper subset of the four forms has independent uniform
  residues because the three-by-three minors are $\pm1$ before
  substitution. Hence its local factor is one. For all four slots,
  the number of triples with no zero form is
  $(p-1)^3-(p-1)(p-2)$. Dividing by $p^3$ and multiplying by
  $(p/(p-1))^4$ yields $\beta_p$. Sign changes leave these factors
  unchanged. Independence across the prime factors of $W$ follows
  by the Chinese remainder theorem.

Taking all or no slots proves the individual fourth moment estimates
since $\prod_p\beta_p$ converges. Expanding the norm of the difference
gives

$$
\|F_*-G\|_4^4
= VL^3 \prod_{p\le w}\beta_p
   \left(\prod_{p>w}\beta_p-1\right)+o_w(L^3),
$$

as the signs of the proper subsets sum to $-1$. This proves the claimed
limit. No uniformity in a growing $W$ is needed.

### Restricting the intermediate vertices

Choose a fixed $h\ge2$ large enough that
$(4q+2)\delta\le\rho/4$, with $\delta=2^{-h}$. We use a weight $U(z)$
between zero and one. On the range $-5L<z<5L$ it vanishes outside $P$.
Construct it as the product of the following continuous periodic functions
evaluated at the indicated arguments. Each function is zero outside its
stated interval on the unit circle, one on its plateau and linear on
the two remaining end strips.

* To impose $0\le z<L$, use $(z+1/2)/(16L)$ with interval
  $[0,1/16]$ and plateau $[\delta/16,(1-\delta)/16]$.
* For a prescribed bit $j$ of $z$, put $T=2^{j+1}$. Use $(z+1/2)/T$
  with interval $[0,1/2]$ or $[1/2,1]$ according to the required bit.
  Remove end strips of width $\delta$ to get its plateau.

The periodic copies of the first interval cannot enter the stated
range. Each piecewise linear function has absolutely summable Fourier
coefficients with sum of absolute values bounded in terms of $q$.
Indeed integrating once by parts leaves a piecewise constant derivative,
whose nonzero Fourier coefficients are $O_q(1/|m|)$ by direct integration.
The original coefficients are therefore $O_q(1/m^2)$ for $m\ne0$.
The absolutely convergent series represents the function by Fourier
inversion for continuous piecewise smooth functions.
Multiplication of the series and substitution of the arguments express
$U(z)$ as a sum of phases $e^{2\pi i\theta z}$ with total absolute
coefficient sum bounded solely in terms of $q$, independently of the bit
positions.

Let $P_0$ be the points of $P$ on every plateau. There are at least
$\rho L/4$ points of **each** parity in $P_0$ for large $L$. Indeed
the range restriction removes at most $2\delta L$ points. For a digit
with $T\ge2^h$ the strip boundaries align with multiples of $1/T$,
and the fraction of all $L$ positions lost is at most $4\delta$. For $T<2^h$ the midpoint
shift keeps every sampled value at least $1/(2T)\ge\delta$ from an
endpoint, so nothing is lost. Starting from $|P|/2$ of each parity
gives the claim.

For fixed $W$, within each parity these plateau points are equidistributed
modulo the odd part $W/2$, up to $o_{q,w}(L)$ errors uniform over
the prescribed digits. To verify this, the range plateau depends only
on the top $h$ bits of $z$ for large $L$. Each digit plateau at
$T\ge2^h$ depends only on the top $h$ bits of $z\bmod T$. The smaller
periods need just their original bit. Thus each parity subset is a
union of disjoint subcubes obtained by fixing at most $h(q+1)+1$
positions. The number of subcubes is bounded in terms of $q$.
In each, a consecutive run of free bits has length tending uniformly
to infinity by the pigeonhole principle. Vary just that run.
It gives a progression of length tending to infinity and power-of-two
step, which is invertible modulo $W/2$. Each residue count differs
from its proportional share by at most one on this progression.
Summing proves the assertion.

### Transferring the walk count

For $x,y\in P$ of opposite parity and $a=f_*$ or $g$, write

$$
T_a=\sum_{d_1+\cdots+d_5=y-x}
 \prod_{i=1}^{5} a(d_i)
 \prod_{j=1}^{4} U(x+d_1+\cdots+d_j).
$$

The intermediate positions lie strictly between $-5L$ and $5L$ on
the support of the step weights. Thus $T_{f_*}$ is no larger than the
desired walk weight. We have

$$
\lim_{w\to\infty}\limsup_{L\to\infty}
L^{-4}\sup_{P,x,y}|T_{f_*}-T_g|=0.
$$

To check this, expand the four vertex weights into their absolutely
summable phase series. For each term, Fourier orthogonality expresses
the step sum, up to a unit phase, as

$$
\int_0^1 e^{-2\pi i(y-x)\alpha}
   \prod_{i=1}^5 A(\alpha+\theta_i)\,d\alpha .
$$

Each shift sums the phases of vertex weights containing that step.
Telescope the product when changing $F_*$ to $G$. In each of the five
terms, use Hölder's inequality with the fourth norm of the difference,
three more fourth norms, and one supremum norm. Norms are unchanged by
the shifts. The preceding estimates give the asserted limit because
$4(3/4)+1=4$ and the absolute coefficient sum is bounded in terms of $q$.

Finally, restrict the four intermediate vertices in $T_g$ to $P_0$
with alternating parities beginning opposite to $x$. All five
differences now have magnitude less than $L$. For each slot there are
at least $\rho L/4$ choices. Their residues modulo $W/2$ are asymptotically
uniform and independent since the vertices are chosen independently.
The factor from the prime 2 is $2^5$. At each odd prime $p\le w$, the
mean product of the five local weights is

$$
1-\frac{p\,1_{x\equiv y\bmod p}-1}{(p-1)^5}
\ \ge\ 1-\frac1{(p-1)^4}.
$$

Indeed the matrix with entries $1/(p-1)$ off the diagonal and zero on
it acts by 1 on constants and $-1/(p-1)$ on vectors of mean zero.
The required mean is $p$ times the $(x,y)$ entry of its fifth power,
as four intermediate residues are averaged. The odd factors together
are at least $\prod_{j\ge2}(1-1/j^2)=1/2$. Therefore, uniformly in the
endpoints and digit choices,

$$
T_g\ \ge\ 16(\rho L/4)^4-o_{q,w}(L^4).
$$

Choose $w$ large enough for the transfer error, then $L$ sufficiently
large at that fixed $w$. This proves $T_{f_*}\ge\rho^4 L^4/64$, as
required. The argument gives no numerical starting width. The finite
certificates in [the register proof](PRIZE_DIVISORS.md#self-contained-finite-certificates)
are independent of this asymptotic argument.
