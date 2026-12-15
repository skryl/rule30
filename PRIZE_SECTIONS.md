# What the right-edge transducer must remember

Fix a time $n$. Read an arbitrary finite initial row from its right end,
continuing with blanks. Bit $j$ is the initial cell at $-j$. After
reading each bit $j$, emit the cell at $n-j$ at time $n$. In these moving
coordinates one step on the packed row is

$$
\Phi(y)=y\mathbin{\mathrm{XOR}}((2y)\mathbin{\mathrm{OR}}(4y)).
$$

**The minimum number of states of a synchronous transducer for
$\Phi^n$ is exactly the number of reachable length-$n$ carry histories
defined below.** At least $2n+1$ are needed for every $n$. Even an
arbitrary message summarizing the first $2n$ input bits must distinguish
all these histories if it lets a decoder process the next $2n$ bits and
recover their corresponding outputs. This concerns a family of seeds.
The [fixed center question](PRIZES.md#3-prediction-cost) gives the
predictor one time index and fixes the seed in advance.

## Reachable histories

Group input bits as $v_j=(y_{2j+1},y_{2j})$. Classify the preceding
pair as $0$ for `00`, $1$ for `01` and $2$ for `10` or `11`.
If $x=2v_j^{(1)}+v_j^{(2)}$, the next value is

$$
S(x,0)=-x\bmod4,\qquad S(x,1)=(x+1)\bmod4,\qquad S(x,2)=3-x.
$$

This reuses [Diagonal.send](Rule30/Diagonal.lean) and the three
classes from [Sections](Rule30/Sections.lean). In `Diagonal.turn`
the preceding **output** pair supplies the class. The raw right-edge
rule takes it from the preceding **input** pair at the same tick.

Start with $H_0$ consisting of the empty word. For each $k\in H_n$
and each $x_0\in\{0,1,2,3\}$, compute $x_{i+1}=S(x_i,k_i)$ for
$0\le i<n$. Collect the words
$(\min(x_i,2))_{0\le i\le n}$ into $H_{n+1}$, removing duplicates.

[PrizeSections.lean](Rule30/PrizeSections.lean) proves the following
in the namespace `Rule30.PrizeSections`.

* `physical`, `step` and `residual` identify the actual output beyond
  a cut with the action of the register holding the preceding pair's
  class at ticks $0,\ldots,n-1$. The initial register is all zeros.
  `register_append` and `reachable_iff` prove the recurrence and show
  every possible register occurs after exactly $n$ input pairs.
  `two_bits` and `bit_closed` give individual bit transitions within
  the same state set.
* `free` recovers the first class by applying the history to an all-blank
  continuation. The last of the first $n$ output pairs has this class,
  since $S(0,k)$ has class $k$. One step with known incoming class is
  invertible by a scan, so equality on all continuations lets us cancel
  that step and iterate. This adapts the freeness proof for
  `Diagonal.Sections` to the raw update.
* `equivalent`, `distinguish` and `message` give the matching obstruction
  for any two distinct reachable registers. A common continuation of
  $n$ pairs exposes the difference on finite initial rows. For the
  lower bound `states`, use two possible first nonzero classes at each
  of $n$ positions, plus the all-zero history.

The small computation below reproduces the state counts from
[lhallee/rule30-open's transducer measurements](https://github.com/lhallee/rule30-open/blob/main/negative-results/complexity/automaton-group-sections.md)
by generating just the reachable histories. The counts here are Python
calculations. The recurrence and the distinction of histories are
proved in Lean.

```python
def extend(history, x):
    out = [min(x, 2)]
    for k in history:
        x = (-x % 4, (x + 1) % 4, 3 - x)[k]
        out.append(min(x, 2))
    return bytes(out)

histories = {b""}
for n in range(1, 17):
    histories = {extend(h, x) for h in histories for x in range(4)}
    if n in (1, 2, 4, 8, 16):
        print(n, len(histories))  # 3, 7, 35, 517, 57741
```

## Two indices on the single seed

There is a separate consequence for the actual prize seed. Following
[TwoIndex](https://github.com/lhallee/rule30-open/blob/main/Rule30Open/Complexity/TwoIndex.md),
call an array $A(i,t)$ 2-automatic if its kernel of sections

$$
(v,w)\longmapsto A(2^e v+r,2^e w+s),\qquad 0\le r,s<2^e,
$$

is finite. The next two conclusions are paper proofs.

1. The array of moving clocks $A(i,t)=x_t(r_i-t)$ is **not 2-automatic**,
   where $r_i$ is the position of tap number $i$ in the moving frame.
   [Counter.flip](Rule30/Counter.lean) gives eventual complementation at
   lag $2^i$. For $i\ge1$ take the least $e$ with $i<2^e$. The sequence
   $w\mapsto A(i,2^e w)$ is row zero of a kernel section and eventually
   complements at lag $2^{i-e}$. The exponents are unbounded. Two such
   sequences with different exponents cannot agree, since the larger
   lag preserves the one with the smaller exponent.
2. The same holds for any array $B(i,t)$ giving the [path correction](PRIZE_TAPS.md#a-lower-bound-at-every-clock)
   $P_i(j)$ at $t=r_i+2j$, even if other entries are arbitrary and
   correctness is required only after a separate finite delay per tap.
   Fix a parity $b$ attained by infinitely many $r_i$ and one such
   earlier tap $k$. For larger matching $i$ and $e$ as above, form
   $B(k,2^{e+1}w+b)\mathbin{\mathrm{XOR}} B(i,2^{e+1}w+b)$.
   This is the XOR of row zero of two kernel sections. The common
   center cancels. At lag $2^{i-e}$ the earlier clock is preserved and
   the later flips, as in [two_corrections](Rule30/PrizeTap.lean).
   Thus even the pairwise XORs give infinitely many sequences.

The first coordinate in both arguments is the **tap number**. Its
moving position $r_i$ can be much larger than $2^i$. These proofs leave
open the automaticity of the physical right-diagonal array in
`TwoIndex` and of the fixed center.
