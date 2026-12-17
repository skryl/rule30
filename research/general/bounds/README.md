# Four limits on Rule 30 computer designs

The [proof plan](../../project/proof_plan/README.md) needs a machine and a way to recognize
when its computation halts. Four Lean results help test candidate designs.

| Proposed design | What the proofs constrain |
| --- | --- |
| Detect a pair anywhere in a fixed window | The wait for a first hit and the window width needed for the guarantee |
| Watch both outer edges with finite memory | The time until the entire view and memory repeat |
| Use a queue that always writes NAND | Every cycle length and the longest wait to enter a cycle |
| Encode each symbol as a fixed binary tile | Which updates can act exactly on every row of tiles |

A computable deadline for an alarm lets us simulate through that deadline
and answer yes or no. If a computable encoder made that alarm fire exactly
when the source program halts, this would decide the halting problem.
That rules out such an alarm for this proof plan.

The first two results concern observations of Rule 30 on the integer
line. The third concerns one proposed machine. The fourth tests a
particular way of simulating another machine. **Rule 30 universality
remains open.**

## When a pair can appear anywhere in a window

Choose a fixed left endpoint $i$ and inspect the same cells on every tick,
including tick zero. For example, a four-cell window contains three possible
starts for the pair `01`. A match at any one of them counts. A test for `10`
is a separate alarm. A pair confined to the very last two cells still
counts, even if it never occurs in the first two.

For a finite patch starting at $a$, of length $L$, between repeating
backgrounds of positive lengths $p$ and $q$, put

$$
D(i)=\lvert i-a\rvert+p+L+q+2.
$$

If the alarm ever fires, it fires by the indicated tick, inclusive.

| Pair | Allowed starts | Deadline |
| --- | --- | --- |
| `01` | $i,i+1,i+2$ | $D(i)+1$ |
| `10` | $i,i+1,i+2$ | $D(i)+1$ |
| `00` | $i,i+1$ | $21D(i-1)+1$ |
| `11` | $i$ | $21D(i)$ |

[OtherAlarm.lean](../../../Rule30/Plan/OtherAlarm.lean) proves the first three
bounds in `mixed_bound` and `zeros_bound`. The executable checks have
correctness theorems `checkMixed_correct` and `checkZeros_correct`.
[ShortAlarm.bounded](../../../Rule30/Plan/ShortAlarm.lean) covers the last row,
and also a single `0` or `1`. These are bounds on simulated ticks.
A smaller window asks a different question. In particular the table leaves
`00`, `01` and `10` at one prescribed pair of sites open.

### Why these particular widths?

The following facts hold even on initial rows without periodic backgrounds.

- **Either orientation of a change.** Pick `01` or `10`. If the initial bits at
  $j,j+1$ differ, the chosen pair appears in every four-cell window starting
  at $i$ by tick $\lvert j-i\rvert+2$ (`from_change`). A uniform row stays
  uniform. This gives the exact first-hit criterion `mixed_iff`.
- **Repeated appearances.** For either mixed pair, arbitrarily late hits in
  that window are equivalent to the row never becoming entirely zero
  (`mixed_returns`). For `00` in three cells, they are equivalent to having
  equal adjacent bits arbitrarily far to the left initially (`zeros_returns`).
  This last condition says the left side never settles into an alternating
  pattern as one looks farther left. It includes the all-zero row.

For the first claim, if three consecutive ticks miss the chosen mixed pair,
the two inner cells must both be zero on the middle tick (`inner`). If this
continues, a longer and longer interval on tick one must be blank (`quiet`).
Two adjacent zeros in an output row force two neighboring input bits to
agree. Eventually that contradicts the initial change at $j$.

For the zero pair, `11` at $i-1,i$ forces `00` somewhere in the three cells
starting at $i$, immediately or one tick later (`next_zeros`). When equal
neighbors occur arbitrarily far to the left and the orbit stays active,
[Recurrence.returns_iff](../../../Rule30/Plan/Recurrence.lean) supplies such `11`
hits arbitrarily late. Extinction makes `00` permanent. An alternating
left tail instead forces the fixed window to become alternating, by
[Pinned.spread](../../../Rule30/Plan/Pinned.lean).

**The widths are sharp for these guarantees.** Repeat `100111110000` on
the entire line, starting a copy at site zero. Each tick advances the
spatial phase by four positions. The following three rows then repeat.

| Tick modulo 3 | Sites 0–2 | Sites 1–3 | Sites 3–4 |
| ---: | --- | --- | --- |
| 0 | `100` | `001` | `11` |
| 1 | `111` | `111` | `10` |
| 2 | `000` | `000` | `01` |

The first window never shows `01`, the second never shows `10` and the
third never shows `00`. Yet the orbit stays active and the initial left side
has equal neighbors arbitrarily far away. See `OtherAlarm.sharp` and
`OtherAlarm.active`. This example concerns the width of the windows.
The numerical deadlines need not be optimal. The example also leaves
open the possibility of a different decision procedure for smaller windows.

### What if the alarm checks exactly two sites?

Choose one of `00`, `01` or `10` at $i,i+1$. Suppose two runs both miss
it at every tick from zero through $n$. On arbitrary initial rows,
`OtherAlarm.silent_prefix` says that if the rows start identical on the
following half-line, they stay identical there through tick $n$.

| Alarm | Half-line | Update of its last cell while the alarm stays silent |
| --- | --- | --- |
| `00` | $j\le i$ | Negate the left neighbor |
| `01` | $j\le i$ | XOR the cell with its left neighbor |
| `10` | $j\le i-1$ | XOR the cell with its left neighbor |

In each case the missing pair lets us compute the boundary bit without
looking farther right (`boundary`). For `10` this uses silence at two
consecutive ticks.

For `10`, agreement initially through $i-1$ also forces agreement through
$i+1$ at each tick $t$ with $t+8\le n$ (`OtherAlarm.silent_ten`). The
proof compares two four-cell windows with a shared input on the left
and arbitrary inputs on the right. If their first pairs differ, a
positive integer at most eight must decrease on every quiet step while
staying positive. Eight such steps are impossible (`sync`).

**Eight steps are necessary.** Put ones at sites $-7,-2,-1$ in both rows.
Add ones at $1,5$ in row A and $0,1$ in row B. Set all other bits to zero.
The pairs at sites $0,1$ evolve as follows.

| Tick | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | `01` | `01` | `11` | `00` | `11` | `00` | `00` | `11` | `10` |
| B | `11` | `00` | `01` | `01` | `01` | `01` | `11` | `00` | `00` |

They differ at site zero initially, yet both avoid `10` through tick
seven (`OtherAlarm.eight_needed`). The eight-step margin concerns how
much agreement follows from silence. It gives no deadline for a first hit.

## Watching both outer edges with a finite memory

At tick $t$ let a reader see **every cell** at positions $j\le a-t$ or
$j\ge b+t$. It sees both half-lines in order, starting from the two moving
cutoffs. Their starting positions $a,b$ may depend on the input. The
half-lines can even overlap at first. The reader carries one of $m$
memory states. It updates that state and tests its alarm using only its
memory and the two views.

For a patch beginning at $s$ with length $L$ and periods $p,q$, define

$$
N=\max(0,a-s+1)+p+\max(0,s+L-b)+q.
$$

[Edges.repeats](../../../Rule30/Edges.lean) proves that two identical combined
states occur by tick $m\cdot 2^N$. Their futures agree forever. Consequently
`Edges.hit_iff` says that any alarm on this information fires at some
$t < m\cdot 2^N$ if it ever fires.

The reason is that a cutoff moves one cell per tick, the maximum speed
of influence. Each new half-line depends entirely on its own previous view
(`step_view`). After a finite initial segment, each view stays spatially
periodic with the corresponding original period length (`periodic_left`
and `periodic_right`). Recording each initial segment and a full copy of its
period takes $N$ bits in total. This determines the entire view (`complete`).
There are at most $m\cdot 2^N$ choices including memory.

For example, put a finite nonempty patch on an all-zero background and
start both cutoffs on the outermost patch cells. Each view consists of
one edge bit followed by zeros, so $N=4$ counts those bits and two
one-bit periods. In fact both edge bits stay constant, and the reader
can only change its memory. A clock with $m$ states can delay its first
report until tick $m-1$. This shows why memory matters and why the
general bound can overestimate the wait.

Turning the bound into a decision procedure requires computable memory
updates and an alarm we can evaluate on the views. An external unbounded
tick counter, or access to the growing interval between the two cutoffs,
lies outside the model. The [one-bit loop](../loop/README.md) moves one cell in
three ticks and can be observed inside that interval.

## The NAND queue has short cycles even if it runs forever

In the [feedback experiment](../feedback/README.md), one logical update shifts a
register and $n\ge1$ queue bits left by one place and appends NAND of the
first two bits. For instance, starting with `0 | 00` gives

```text
0 | 00  →  0 | 01  →  0 | 11  →  1 | 11  →  1 | 10  →  1 | 00  →  0 | 01  →  …
```

This five-state cycle begins after one update.
[QueuePeriod.lean](../../../Rule30/QueuePeriod.lean) analyzes
[FixedQueue.iterate](../../../Rule30/FixedQueue.lean) on all $n+1$-bit inputs.

| Queue bits $n$ | Possible cycle lengths | Longest transient |
| ---: | --- | ---: |
| 1 | 3 | 1 |
| 2 | 5 | 2 |
| 3 | 7 | 5 |
| 4 | 3, 9 | 6 |
| 7 | 3, 5, 15 | 9 |

A cycle length means the **least** positive period once the machine starts
repeating. A transient counts the updates before entering that cycle.

- `eventual` and `delay_sharp` give the exact longest transient $B$. It is
  $n$ for $n=1,2$ and $n+2$ thereafter. The inputs `0 | 0` and `0 | 10` attain
  the first two bounds. For $n\ge3$, use `011` followed by $n-2$ zeros,
  reading the register first.
- `spectrum` gives exactly the divisors greater than one of $2n+1$.
  All zeros reach the full $2n+1$ cycle after one update (`zero_cycle`,
  `zero_least`). For four queue bits, `0 | 1101` instead runs through
  `1 | 1011` and `1 | 0110` and returns to its starting state.
- `hit_iff` gives a finite test for any alarm on this state alone. It
  suffices to check $0\le t<B+2n+1$, counting logical updates.

### The short proof behind the bound

Let $x_j$ be the register after $j$ updates. The whole state consists of
$x_j,\ldots,x_{j+n}$ (`window`). The next appended bit satisfies

$$
x_{j+n+1}=\neg(x_j\land x_{j+1}).
$$

Apply this equation twice. For $j\ge1$ the result is

$$
x_{j+2n+1}=x_j\land(x_{j-1}\lor x_{j+1}).
$$

So a jump of $2n+1$ turns an isolated `1` into a `0` and keeps all other
bits (`recurrence`, `filter`). Three successive NAND outputs cannot be
`010`. The two output zeros would require both inputs of the middle
NAND to be one. From $j=n+2$ onward all three bits in the test are NAND
outputs, so no further change is possible under that jump. For $n=1,2$
the overlap of the inputs rules out isolated ones even earlier.

The least period divides $2n+1$ (`least_dvd`). A fixed point would require
a bit equal to its own negation (`no_fixed`). To attain a divisor $d>1$
smaller than $2n+1$, start with the full cycle of a shorter queue of
length $(d-1)/2$. That cycle has period $d$. The difference between
the two queue lengths is a multiple of $d$, so the same periodic sequence
satisfies the longer queue's recurrence. Its first $n+1$ bits initialize
the longer machine.

The physical queue examples currently cover **three rotations**.
`readout_iff` is conditional on correct readout at every checkpoint for
all time. Even with that guarantee it would constrain only alarms on the
decoded queue state. Other physical cells, the ticks between checkpoints
and different update rules remain available for the universality search.

## Which updates can a row of tiles implement?

Suppose we want every pair of adjacent bits to compute NAND in parallel.
Could we replace each bit by a longer binary tile and let Rule 30 do the
work? [BlockAction.lean](../../../Rule30/BlockAction.lean) rules this out under
the following requirements, stated in `BlockAction.Exact`.

1. Give each symbol a distinct binary tile of the same width $w>0$.
2. Allow **every** sequence of symbols on the integer line. Concatenate
   the tiles with no gaps.
3. Use one fixed number $T$ of Rule 30 ticks and one fixed integer offset
   $s$. Every output bit at position $i+s$ must equal bit $i$ of the
   newly encoded row, including at tile boundaries. Each new symbol is
   $f(a,b)$, where $a$ is the previous symbol to the left and $b$ is the
   current symbol.

### How a single changed symbol constrains the update

Change only the symbol in tile zero. Let $k$ be the rightmost bit where
the two tiles differ, numbered from zero at the left. Rule 30 sends that
difference exactly one site right per tick because the left input enters
through XOR ([Rightmost.after](../../../Rule30/Front.lean)). In output coordinates
it lands at $k+d$, where $d=T-s$. Only tiles zero and one can have
changed, since only their updates read tile zero (`Exact.position`).

For at least two symbols, `Exact.bounds` gives $0\le d\le w$. Choose the
smallest and largest possible $k$ among distinct tile pairs. A negative
$d$ would put the smallest difference too far left. A displacement above
$w$ would put the largest one too far right even in tile one.

- At $d=0$, the left symbol has no effect. The update permutes the
  current symbols and preserves the position of each pair's last differing
  bit (`Exact.front`, `Exact.power`).
- At $0<d<w$, at least four distinct symbols are necessary
  (`Exact.fractional`). The smallest last difference must stay in tile
  zero and the largest must enter tile one. Using these changes on
  adjacent inputs gives two pairs of distinct outputs. The pairs differ
  from each other at a bit where each pair agrees internally.
- At $d=w$, for each fixed $b$ the map $a\mapsto f(a,b)$ preserves the
  last differing bit (`Exact.control`). Apply a finite list of these maps
  in order, then repeat that whole list $2^w$ times in total. Every
  starting symbol returns to itself (`Exact.word_power`). The proof
  doubles the repetition count to restore one more bit at a time,
  working from right to left. This is a bound on repeatedly applying the
  same list of maps to one symbol. It gives no period for the entire row.

### Two or three symbols

For bits, `BlockAction.binary` leaves six candidate truth tables.
When $d=0$ the answer is $b$ or its complement. When $d=w$ it is
$a$, its complement, XOR or XNOR. NAND fails both tests. For example,
fixing $b=0$ makes NAND forget $a$, which is impossible at $d=w$.

For three symbols, `BlockAction.ternary` forces one common fixed symbol
$x$. At $d=0$ we have $f(a,x)=x$ for every $a$. At $d=w$ we have
$f(x,b)=x$ for every $b$. Reading the three codewords from the right,
the first bit where they disagree splits them into a pair and a singleton.
Every map preserving the position of the last difference must fix that
singleton (`ternary_fixed`). A three-cycle is impossible for those maps.

Passing these tests does not establish that a code exists. They leave
open designs that restrict which tiles may touch, read only selected
bits, or use different roles for command and register cells. A NAND
gate somewhere in a Rule 30 orbit does not have to update an entire
row of interchangeable tiles.

## Verify the proofs

After building the dependencies with `lake build`, check the four sources
directly or run the project audit with `make proofs`.

```sh
lake env lean Rule30/Plan/OtherAlarm.lean
lake env lean Rule30/Edges.lean
lake env lean Rule30/QueuePeriod.lean
lake env lean Rule30/BlockAction.lean
```
