# An autonomous unary counter in Rule 30

Every four ticks, a growing word can add up to three units to a
counter or consume one unit. A subtraction at zero is exactly the
stationary signal 01 at sites 0 and 1. There is no deadline in the
row. A separate finite controller can read the updated count in a
two-way case and use it in a new NAND operation.

    python3 -m research watch_unary --sample --depth 3
    python3 -m research watch_unary --sample --depth 4
    python3 -m research watch_unary 6 8 1 0 --depth 70
    python3 -m research watch_unary 6 8 1 0 --pairs 5 --ops '1?'

## How the count is stored

With the period-seven left background of [Watched](../../general/watched/README.md),
start at site 1 and count consecutive copies of `0100110` in increasing
site order. Each copy is the seven-bit integer 50 with its least
significant bit first. The word beyond the last copy is the payload.
A finite patch has an all-zero right tail.

Write $B(x)=50+128x$. An initial counter $d$ with payload $x$ is
the raw integer $B^d(x)$, where $x$ does not itself begin with this
block. The inverse is unique. The first payload site is $1+7d$.
A pass $W$ applies four Rule 30 ticks with left inputs 0, 1, 1, 1.

* For even $x$, $W(B(x))=B(W(x))$. All existing copies survive.
  The beginning of $W(x)$ supplies zero to three new copies.
  The first 25 bits of $x$ determine this increment.
* For odd $x$ and positive $d$, the new count is exactly $d-1$.
  The new payload $W(B(x))$ begins with the seven-bit integer 90.
* For odd $x$ and zero $d$, the detector already reads 01.

These statements hold for every finite initial word and every live
step. They govern the **entire** right suffix, whose last 1 advances
four cells per pass for a nonempty word. Every earlier tick is silent.
The counter is physical. Its position and the length of the word can
both change during the computation.

[Shield](../../../Rule30/WatchShield.lean) proves the block identity and the
odd case. [Unary](../../../Rule30/WatchUnary.lean) proves unique decoding.
[Rises](../../../Rule30/WatchRises.lean) checks the four possible prefix lengths.
After excluding old copies, 20 prefixes can produce one block, 16
can produce two, 12 can produce three and none can produce four.
[Depth](../../../Rule30/WatchDepth.lean) proves the locality bound.
[Counter](../../../Rule30/WatchCounter.lean) and [Scale](../../../Rule30/WatchScale.lean)
prove the full-row simulation and that adding $k$ leading blocks raises
all depths by $k$ before the first attempted subtraction at zero.

## Several changes of direction on one orbit

Payload 517720 gives the following run from depth three. This table
lists the changes and the final report. The payload is recalculated
on every intervening pass.

| Tick | 0 | 8 | 28 | 52 | 96 | 116 | 164 | 184 | 224 | 268 | 308 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Depth | 3 | 2 | 3 | 2 | 1 | 2 | 1 | 2 | 1 | 0 | report |

The first report is at tick 4, 92, 264 or 308 for starting counts
0, 1, 2 or 3 respectively. Every starting count at least four gives
permanent silence. At tick 336 its payload belongs to a closed set.
[Excursion](../../../Rule30/WatchExcursion.lean) proves this classification
over all starting counts.

## Two independent predicates and a signed update

Choose any two four-bit truth tables $g,h$. Their entries are indexed
by $a+2b$. Take row $g$, column $h$ of `LAYOUT` in
[watch_unary.py](watch_unary.py). The initial payload is

    LAYOUT[g][h] | (a << 15) | (b << 16) | (extra << 140)

All 256 constants fit in 31 bits and leave both operand positions clear.
The extra suffix is arbitrary. Sites $16+7d$ and $17+7d$ hold the
operands. Define $u=g(a,b)$ and $q=h(a,b)$. The first pass **always**
creates one new block. By tick 120 the net effect is as follows.

| Condition | Result |
| --- | --- |
| $u=1$ and $d=0$ | First report before tick 120 |
| $u=1$ and $d>0$ | Depth $d-1$, permanent silence |
| $u=0$ | Depth $d+1$, permanent silence |

On either continuing branch put $k=d-u$ and $m=1-u$. At ticks
$121+8j$ and $125+8j$ for every $j$ from zero onwards, site $7+7k$
holds $m$. It selects site $3+7k$ when $m=0$ and site $8+7k$ when
$m=1$. The selected site carries $1-q$, then $q$. The other carries
one at both ticks. In particular, for an initial count of one, the
chosen signal recurs at either site 3 or site 15.

[Travel](../../../Rule30/WatchTravel.lean) transfers finite computations to
arbitrary upper words. [Policies](../../../Rule30/WatchPolicies.lean) checks
1,024 cases in the Lean kernel. [Policy](../../../Rule30/WatchPolicy.lean)
proves the signed update and exact detection criterion.
[Lane](../../../Rule30/WatchLane.lean) locates the recurring signals.

## Use the new count in a later write

Here the initial count is one, so the two possible new counts are zero
and two. The operands start at sites 23 and 24. Use the period-155
controller of [Watch Program](../program/README.md) with

    (3,) * (30 + 2*pairs) + RELEASE + assemble(ops, FINAL)

The same command list works for every $g,h,a,b$. The right word is
$B(x)$ starting at site 1. Every cell on both sides is initialized
once. Set $T=120+8\,\mathrm{pairs}$.

* At $T$, the two leading blocks are present exactly when $m=1$.
* If $q=1$, the first 01 appears at $T+22$ for count zero or $T+45$
  for count two.
* If $q=0$, site 2 at $T+45$ holds $m$, the indicator of count two.
  The next instruction starts immediately. NAND consumes this bit
  and the operand at site −5. The result is at site 2 after 100 ticks.
  The remaining commands can use NAND, clear and early tests in any
  order.

For XOR as $g$, AND as $h$, five pairs and commands `1?`, inputs 01
and 10 reach count zero. Site 2 is zero at tick 205, then one at 305,
and the first report is at 306. Input 11 reaches count two and exits
at 205. Input 00 reaches count two and keeps the detector silent
forever.

[Handoff](../../../Rule30/WatchHandoff.lean), [Readback](../../../Rule30/WatchReadback.lean)
and [Resume](../../../Rule30/WatchResume.lean) prove the read, timing, second
write and arbitrary continuation. [UnaryCode](../../../Rule30/WatchUnaryCode.lean)
supplies both fixed-tail encodings.

## A single-cell comparison

    python3 -m research watch_unary 6 6 0 0 --pairs 5 --ops=-
    python3 -m research watch_unary 6 6 0 0 --pairs 5 --ops=- --change 2

Use equal predicate results and one clear as the continuation. In a
second run flip one bit at tick $122+8r$, where $r$ is any displayed
pair before release. The position is site 2 for count zero or site
16 for count two. This reverses the independent output and preserves
the new count. For count zero it changes a first report at $T+22$
into permanent silence. For count two it changes permanent silence
into a first report at $T+45$. [UnaryFlip](../../../Rule30/WatchUnaryFlip.lean)
and [UnaryChange](../../../Rule30/WatchUnaryChange.lean) prove both cases for
arbitrary waits before and after the change. This comparison is
separate from the unedited computation.

## Limit

The count can start arbitrarily large. With the original period-seven
left half, [the deadline theorem](../deadline/README.md) proves that
every starting count of 87 or more stays silent for every payload.
It also bounds the first hit uniformly at smaller counts. The release
circuit uses a different period-155 controller and falls outside the
theorem. The special 256 programs settle into the recurring
signal after one signed update. The release circuit reads the zero
versus two outcome from starting depth one. A universal reduction
would still need repeatable programmable updates on growing storage
and a proof that the resulting detector recognizes source halting.
