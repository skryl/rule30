# A word stored in the delay of a Rule 30 pulse

Give the same traveling pulse two independent input words. The first
word changes the pulse one bit at a time. The second asks about the
result. After the pulse has passed both inputs, the difference of their
values is still present in **every sufficiently late row**, in a strip
moving west through cells that started out identical on all inputs.

Two further studies ask what a generated bit can do next.
The [pulse receivers](RECEIVERS.md) use a delay to write a register
and let that register control later arithmetic. The [five-cell seed](FIVE.md)
gives a much smaller example of ongoing conditional writes. Its four
controller bits and arbitrarily many deeper bits run on one orbit.
On the same background the [work tape](TAPE.md) accepts any literal
input word. A pair of instructions updates its first four cells and
uses the result in the next cell.

The three original installations below use ordinary Rule 30 from the
initial row. Each observation reads the running system without editing it.

| Installation | What continues | What the observer sees |
| --- | --- | --- |
| [Order](../../../Rule30/GridDelayOrderPath.lean) | Infinitely many laps on a common periodic background | One moving cell at every tick. A high occurs exactly when the generated number is at most the query. |
| [Drift](../../../Rule30/GridDelayListener.lean) | The final parity selects increasing or decreasing motion relative to a clock. Both continue forever. | A different moving cell at every tick. Its first high is one tick after a decreasing counter reaches zero. Increasing runs stay low. |
| [Signed updates](../../../Rule30/GridDelayStore.lean) | Any finite list of additions and subtractions, with nondestructive zero tests between them | The same 65 sites at every tick, for every input. A report occurs exactly when the final balance differs from the query. |

The two moving paths are explicit functions of the current tick.
Neither uses a previous observation, the input length or a running
counter. The fixed detector requires a terminal section. Preserving it
on the endless installation remains open.

## What gets written

Read bits from left to right, **least significant first**. Start with
a low bit. Each input 1 flips it. Each input 0 leaves it alone. The
successive values are the prefix parities. Write P for the number
they spell and Q for the number spelled directly by the query.

For example, input `101` generates `110`, so P is 3. Query `001`
asks about 4. Order reports on this pair. With query `010` it stays
silent. Every n-bit output is possible because successive changes
recover the input.

The installer emits literal turns and tests from the
[Weave packets](../../forward_loom/weave/README.md). For digit i it
emits a turn on a raw 1, then 2^i tests of the current bit against 1.
The generated value occurs in a physical cell of the pulse after each
digit. A successful test costs 34 extra ticks. The return pass emits
one turn per input 1 and two per input 0, in reverse order. Thus the
writer has exactly 2n turns and restores its initial bit. It never
needs the computed parity word. Testing each query bit 2^i times
contributes 2^n − 1 − Q matches.

The [physical cut](../../../Rule30/GridDelayOrderCut.lean) separates
the query on the west from the writer on the east. At each width either
side can be changed independently. The compiler uses exponentially
many literal tests, so the capacity in bits grows logarithmically with
the physical length of this writer.

## An endless counter with a comparison

One repeated packet contains a turn, seven tests of 1, five tests of
0 and another turn. It occupies 49,104 cells. The two turns regenerate
the incoming bit. A low incoming bit makes seven successful tests and
takes 37,774 ticks. A high bit makes five and takes 37,706 ticks. The
idle field has period 34 in time. Each packet restores its phase, so
the west can repeat the same packet forever. The east is blank.

In Order the pulse enters this tail low. For words of common length n
put N = max(1, 2^n − 1). With a little padding, the finite writer and
query together take exactly N packet widths. Their total score is
N + P − Q. In coordinates r = physical site − tick the packet boundaries
are 49,104 apart. The pulse first departs from the idle clock at the
boundary after j further packets at tick

```
699 + 37,536 N + 34 (N + P − Q) + 37,774 j.
```

The pulse keeps moving after the comparison. The
[carry proof](../../../Rule30/GridDelayOrderCarry.lean) shows that
its next m arrivals use only the 34-cell tip and the m packets ahead
of it. Everything above the tip can be replaced arbitrarily. In a
separate diagnostic, installing that tip 34d ticks early advances
every later arrival by 34d ticks. No replacement is made on the
ordinary orbit.

### Locating the read without following the pulse

Set W = 0 at widths 0 and 1, and W = 4096^(n−1) otherwise. Translate
the finite material west by W whole periods relative to the end of
the writer. This uses the length alone. The blank east begins at site
957 − 49,104 W. At a candidate tick 701 + 37,740 k, the path uses
the following calculation.

1. Recover a possible width as 1 + floor(log₂ k / 12), using 1 at k = 0.
2. With that width compute N and W. Use site 697 − 11,364 k when
   1111 W + 6 N ≤ k ≤ 1111 W + 7 N.
3. At every other tick, including candidates outside the window, use
   the always blank site t + 957.

The windows for smaller widths sample the blank east. In the chosen
window write F = 1111 W + 6 N. Two ticks before a candidate sample,
the actual arrival is 34(k + P − F − Q) ticks away. If P > Q, every
remaining candidate is early. Its five-cell input is `10001`, which
writes 0. If P ≤ Q, k = F + Q − P is in the window. The edge is there,
the input is `10000` and the gate writes 1. This is a witness. An
earlier high is possible on a positive input.

The [memory theorem](../../../Rule30/GridDelayOrderMemory.lean) shows
that at a common query the 2^n possible histories remain distinct
at every sufficiently late tick. Their entire distinguishing interval
has length at most 175,000 + 90(2^n − 1), and moves past every fixed
western location. The proof looks to the next packet boundary, less
than 37,774 ticks ahead, and bounds the backward cone of its leading
edge. The [state lower bound](../../../Rule30/GridDelayOrderBound.lean)
requires at least 2^n states of a deterministic one-pass reader even
when reading the actual finite physical patch at a known width. The
same bound holds when reading the raw input followed by the query.

### Letting the generated bit steer

[Drift](../../../Rule30/GridDelayDrift.lean) replaces a raw 1 by
17 turns, omits the closing turns and adds enough initial misses for
the correct clock phase. The last generated parity now enters every
lap. The first turn writes its complement, which controls the test
durations. The second turn restores it. Relative to 37,740 ticks the
counter grows or falls by one 34-tick unit per lap.

With H the number of raw ones and K = 2^n − 1, the initial balance is
2969 ceil(K/34) + 477 H + P. On a decreasing input with balance B the
first high is at site 725 − 11,364 B and tick 726 + 37,740 B. At the
other ticks the path checks a low among the five nearest cells in an
unused turn. The installer does not need B. In particular the formula
for the first high is a prediction, separate from the listener.

## Signed updates and a stationary alarm

The finite version uses [Balance](../../forward_loom/balance/README.md)
with 27 physical tests per logical test. The delay per point is now
918 ticks. Each update generates a fresh prefix-parity number from
its operand. Complementary tests allow either sign while keeping
the reference date independent of the sign and the letters.

Whenever the current balance is nonnegative, one raw cell is low
exactly at zero and high for every positive value. Two lower neighbors
are zero. The [next gate](../../../Rule30/GridDelayGate.lean) copies
the bit one site west on the next tick. The same pulse then performs
the remaining updates. A separate [bank](../../../Rule30/GridDelayBank.lean)
repeats each test 106 times. The delay of a unit equals the duration
of 51 pairs of turns. The index of the first low among 2^n prescribed
sites gives P on one row, and repeated reads are possible every
1,908 ticks for any preselected number of reads.

The final detector checks the 65-bit word `0x146d26657d986d44` on
sites −64 through 0, lowest site first. Its periodic western tail
has period 143. This finite version permits arbitrary operands,
widths and lengths of instruction lists. Each individual list is
fixed before launch.

## Replay

From the repository root run the following commands.

```sh
make orbit_fast
python -m research.general.grid_delay.grid_order 0 1 --raw
python -m research.general.grid_delay.grid_drift 11 --laps 4
python -m research.general.grid_delay.grid_delay --raw '' '' +1 -1 +1
GRID_DELAY_LONG=1 python -m unittest discover -s tests/python/general -p test_grid_delay.py
lake build Rule30.GridDelayOrderCarry
```

On the four one-bit Order inputs the ordinary cone gave the following
samples. No intervening assignments or resets occur.

| Writer | Query | Tick 227,141 | Tick 264,881 |
| --- | --- | --- | --- |
| 0 | 0 | 1 | 0 |
| 0 | 1 | 1 | 1 |
| 1 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 |

The signed example reads `000`, `001`, `000`, `001` at four consecutive
counter tests, and the fixed detector reports at tick 2,024,717. The
Python check samples those gates and the late decision. Lean covers
all ticks. The raw Order replay covers widths zero and one. Larger
windows become expensive very quickly.

## What still limits the construction

The stored delay and the regenerated bit play different roles.
The bit controls the next packet. The delay controls when its edge
reaches a gate. The `lockstep` theorem shows that two pulses with the
same bit and the same pending packets preserve their time separation
exactly. These packets alone cannot let the zero result redirect
future instructions. No general tape head, autonomous choice of a new
operation at zero, or universal source is established. The receivers
change the waiting cells to make the delay affect a local operation.
Whether such a receiver can redirect an endless stream of packets
remains open.
