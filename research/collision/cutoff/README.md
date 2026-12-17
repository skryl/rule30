# A stationary Bobbin Lace alarm with independent input slots

Write two equal-length binary words into separate positions in the
initial Rule 30 row. Watch the 16 cells at sites **12 through 27** on
every tick. The word `0000100011100001` occurs exactly once if
[Bobbin Lace](../../bobbin/lace/README.md) exhausts, and never otherwise. For a
positive input of length n per word the only occurrence is at tick
**13572n + 192**. Site 12 stays high forever starting one tick later
on *all* inputs.

The patch has **62554n + 907** cells between fixed exteriors of
period two on the west and twenty on the east. Each operand controls
its own disjoint region. Length determines the apparatus. No pair
comparison, population computation or equality answer enters the
initialization.

This implements the exhaustion predicate on a restricted family,
by comparing the inputs inside Rule 30. The source has an actual
growing mismatch record on some negative runs. The alarm circuit
retains only the accumulated delay. It does not reproduce that
growing FIFO or provide a universal interpreter.

## What is being compared

Bobbin uses the cyclic appendants 10000, 00100, 01000, 0, 00110.
For each paired input a,b concatenate twenty X/Y records in this order.

```
X a bbbb aaaaa b aaaa XXXX
```

Here X = 01000 encodes zero and Y = 00100 encodes one. End with
three X records and one literal zero. The source tape is 100n+16
bits long. [Lace.equality](../../../Rule30/BobbinLaceEqual.lean) proves that
this tape eventually empties precisely when all pairs agree.

## How the comparison runs

In the [weighted trit register](../../general/weighted/README.md), write A and B for
the two swaps, M for the merge, P for the delayed B, and N for
the accelerated A. Start the register in state 1. For each pair
use eleven commands in execution order.

| Packet numbers | Choice |
|---|---|
| 1 | A |
| 2 | A for a = 1, B for a = 0 |
| 3 and 4 | NB for b = 1, MN for b = 0 |
| 5 through 11 | PMNPMNM |

Two packets take 432 ticks and leave the first operand in state
0 or 1. After four packets the state is 0 on agreement and 2 on
disagreement. The remaining seven packets return the register to
1. The group consumes 3586 cells and takes 2340 ticks on agreement
or 2400 on disagreement. The running displacement therefore
accumulates 60 extra sites per mismatch.

Number pairs in execution order from i = 0. Put
`j = 132 + 8266n − 3586i`. On the physical initial row the
first operand occupies a slot from j−652 through j−327. The second
uses j−1304 through j−653. Site j−578 copies a and site j−870
copies b. [The replacement proof](../../../Rule30/CollisionCutoffInput.lean)
allows either operand to change, leaving every site outside
its specified slot fixed. The alternatives differ at 72 sites
for a and 112 sites for b, so these are independent blocks.

## Why a late pulse cannot ring

The general [cutoff theorem](../../../Rule30/CollisionCutoffGate.lean)
applies to any weighted program starting and ending in state 1
of duration T+60k, with 60k at most T. Use T = 2340n here.
After the program come G = floor(T/20)+2 [guard tiles](../chain/README.md)
of length 156. A pulse traverses each one in 96 ticks. Without
the cutoff the [indexed receiver](../../../Rule30/CollisionIndex.lean) would
eventually report even a late arrival.

Let D = T+96G. Until and including D the leftmost ray needed by
the detector is P = 12−D. All cells to its west can therefore
be chosen without affecting any earlier result. At rays P,P+1,
moving east at one cell per tick, the [clock](../../../Rule30/CollisionCutoffClock.lean)
is still the same through D even when the pulse arrives on time.
The [route proof](../../../Rule30/CollisionCutoffRoute.lean) covers every
tick in every tile. This common clock permits one backward
construction of the entire western timing region. At D+1, it
produces an alternating half-line through site 12 ending in a high.
Rule 30 preserves that whole half-line regardless of the eastern
data, and the tested word starts with a zero.

The [source equivalence](../../../Rule30/CollisionCutoffLace.lean) thus
requires no clock input to the detector and excludes every later
false alarm. The physical delay and patch width are linear.
Computing the western stripe by direct inversion takes quadratic
work in its length.

## Replay

```sh
make orbit_fast preload_fast
python -m research collision_cutoff 1011 1011
python -m research collision_cutoff 1011 1101
COLLISION_CUTOFF_FULL=1 python -m unittest discover -s tests -p test_collision_cutoff.py
```

The first example rings at 54480. The second stays silent.
Both rows have 251123 explicit cells. The replay follows the raw
trit contacts and the fixed window through 175 ticks after the
cutoff. Lean proves the statement for every later tick.
