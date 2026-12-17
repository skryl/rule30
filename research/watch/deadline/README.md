# A uniform deadline for the Watched alarm

Fix sites **0 and 1** and test for **01** at every tick, including
tick zero. At every initial site i ≤ 0 put the bit of `0010011` with
index i modulo seven, starting the indices at zero. **Every bit to the
right is free**, even on an infinite nonperiodic row.

If the alarm ever fires, its first hit is strictly before

$$
D = 4\cdot 123^{87}\text{ ticks}.
$$

This bound is deliberately loose. It does not depend on the length,
content or eventual period of the input. The controller itself has no
deadline. The bound is a theorem about its behavior.

**Consequence for universality.** With this left half and detector,
there is a decision procedure for eventual firing. Only initial sites
1 through D on the right can affect the answer. An effective reduction
of arbitrary halting to this test would decide the halting problem.
In particular the [hexadecimal word machine](../../general/watched/README.md) cannot use its
current stop predicate for such a reduction. The theorem leaves other
observations, other left halves and Rule 30 universality open.

[Lean statements](../../../Rule30/WatchBound.lean) ·
[Decision procedure](watch_deadline.py) ·
[Proof plan](../../project/proof_plan/README.md)

## Two inputs separated by one bit

```sh
python3 -m research watch_deadline 0x88aa2
python3 -m research watch_deadline 0x882a2
python3 -m research watch_deadline 0x71a09
```

The outputs are a first hit at tick 108, permanent silence certified
at tick 68, and a first hit at tick 240. The second answer needs just
17 passes. The checker follows the same four-tick recurrence as the
physical row. At the first failure of a necessary decrease it can stop
with a proof of silence. No timeout is used to infer a negative result.

By default the argument is the hexadecimal machine's input, starting
at site 2 with site 1 zero. Use `--raw` to begin at site 1 instead.
For example `--raw 1` reports immediately.

## Why counting the old blocks works

Read the positive sites in increasing order, least significant bit
first. For a finite word x, let F(x) apply four ticks of

$$
x \gets (2x+c)\;\mathrm{XOR}\;(x\;\mathrm{OR}\;\lfloor x/2\rfloor),
\qquad c=0,1,1,1.
$$

As long as x is even, this advances the entire row through four
silent ticks. A report on the new row counts at the next pass boundary.
An odd x reports now. The left half supplies the four successive
boundary bits on its own.

The seven-site block `0100110` is the integer 50 in this order.
Prepend one copy by writing B(x) = 50 + 128x. The
[block identities](../../../Rule30/WatchShield.lean) give

* F(B(x)) = B(F(x)) for even x.
* F(B(x)) begins with 90 modulo 128 for odd x.

Start with d copies followed by x. Track only the d original copies.
Keep any newly generated copies inside the evolving word. Put

$$
G(x)=\begin{cases}F(x)&x\text{ even},\\
 F(B(x))&x\text{ odd} .\end{cases}
$$

Every odd step of G consumes one original block or reports if none
remain. By [induction on passes](../../../Rule30/WatchDescent.lean), the
first hit is at tick 4j exactly when the j-th word of the G orbit is
odd and exactly d earlier words were odd. The input is word zero.

**One payload, thirteen different first hits.** Put
`0xf4ab6c27b06eee27` after the d blocks. For d from 0 through 12 the
first hits occur at the following ticks, in order.

```text
0  32  76  128  180  232  284  336  388  440  492  536  580
```

For every d ≥ 13 the run stays silent forever.
[WatchWitness.lean](../../../Rule30/WatchWitness.lean) proves this threshold
for this one payload. The general bound of 87 is an upper bound
across **all** payloads. Its sharpness is unknown.

## Two local inequalities

Each function in this table takes a finite word. A bracket is 1 when
its condition holds and 0 otherwise.

| Function | Range | Required inequalities |
| --- | --- | --- |
| R (budget) | 0 to 87 | $R(x) \ge [x\text{ odd}] + R(G(x))$ |
| P (pace) | 0 to 122 | $P(x)>0$ for odd x. For even x with $P(F(x))>0$, require $P(x) \ge [x\bmod 128\ne 50]+P(F(x))$. |

Summing the first inequality along G bounds the total number of
odd words by 87. To report after 87 initial blocks would take at
least 88 odd words. **No reporting row can begin with 87 blocks**,
including a row reached after any number of silent passes.

Working backward from a report, the second inequality gives positive
P at every earlier pass. If a reporting word starts with B, removing
that block gives another reporting word. This follows from the
odd-visit description above.

Define a base-123 number with k digits by

$$
V_0(x)=0,\qquad
V_{k+1}(x)=123^k P(x)+[x\bmod128=50]\,V_k(\lfloor x/128\rfloor).
$$

While a reporting run is silent, $V_{87}$ strictly decreases on
every pass. Here is the induction on k, assuming fewer than k leading
blocks and an even reporting word.

1. Without a leading block, P drops by at least one. The lower
   digits together are worth less than one unit of the leading digit.
2. With a leading block B(z), P cannot increase. If z is even, the
   block survives and the induction hypothesis applies to z.
3. If z is odd, the new prefix is 90. The old suffix had positive
   value, and all the new lower digits are zero.

At a report the value is still positive. Thus fewer than $123^{87}$
passes precede the first hit. [WatchDeadline](../../../Rule30/WatchDeadline.lean)
proves this for finite words. For an arbitrary right half, suppose
a hit occurs at tick t. Replace everything beyond site $t+D+1$ by
zeros. The finite word still hits at t and therefore hits before D.
The light cone of that earlier hit also lies inside the retained
prefix. [WatchWindow](../../../Rule30/WatchWindow.lean) proves this transfer.

## How to check the finite part

The functions are binary trees reading low bits first. A leaf is a
rank. An internal node carries an upper bound on the leaves below it.

| Tree | Leaves | Maximum bits read | Proof |
| --- | ---: | ---: | --- |
| P | 13,324 | 43 | [Pace](../../../Rule30/WatchTreePace.lean) |
| R | 293,318 | 71 | [Budget](../../../Rule30/WatchCertificate/Root.lean) |

The checker descends the input and output trees together. Eight
input bits determine four output bits of F. Prepending B in the
odd case fixes seven more output bits. Each subsequent input bit
determines another output bit by a nine-site Rule 30 calculation.
When the target's upper bound suffices, every extension of that
prefix passes. Otherwise the verifier checks both possible next bits.

[Soundness](../../../Rule30/WatchTreeSound.lean), [the four ticks](../../../Rule30/WatchTreePass.lean),
[verification](../../../Rule30/WatchTreeVerify.lean) and [coverage](../../../Rule30/WatchTreePortion.lean)
connect the finite computations to all words. Lean checks the
tables by kernel reduction. The large proof is split across files
so that each part can be checked separately.

```sh
lake build Rule30.WatchBound Rule30.WatchWitness
make watch-replay
python3 -m unittest discover -s tests -p 'test_watch_deadline.py'
```

The [C++ replay](../../../tests/native/watch_certificate.cpp) reads the compressed
trees from the Lean sources. It applies a literal eight-entry truth
table, considers every incoming four-bit extension for even words
and splits prefixes when necessary. The [Python example](watch_deadline.py)
only needs P. [WatchDecide](../../../Rule30/WatchDecide.lean) proves the
early stopping rule and [WatchBound](../../../Rule30/WatchBound.lean) specializes
it to the two checked trees, the raw row and the digit machine.
Neither external replay is a premise of the Lean proof.

## Reproducing the search

A prefix of width w has up to sixteen successors at that precision.
The [search](../../../scripts/watch_ranks.cpp) forms the directed graph of these
possibilities. A cycle charging a positive cost prevents a rank from
decreasing as required. Such a cycle can be an artifact of forgotten
high bits. The search splits affected prefixes, analyzes the new
strongly connected components and repeats. For P it can discard
cycles with no possible path to an odd word.

The remaining constraints propagate backward from odd words. The
search then tries to merge siblings while respecting all inequalities.
These are search choices. The [source generator](../../../scripts/watch_certificates.py)
packages the two resulting functions and divides the checks into
lemmas. The verifier checks every prefix even if the search considered
it irrelevant.

To reproduce the 38 generated files on Linux with GCC, allow about
a gigabyte for the C++ graph and several minutes for the search.

```sh
out=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra scripts/watch_ranks.cpp -o "$out/search"
(ulimit -s 65536 && "$out/search" "$out/p.tree" "$out/b.tree")
python3 scripts/watch_certificates.py "$out/p.tree" "$out/b.tree" "$out"
cmp Rule30/WatchTreePace.lean "$out/WatchTreePace.lean"
diff -rq Rule30/WatchCertificate "$out/WatchCertificate"
```

Rebuilding from the checked-in Lean files skips the search entirely.
