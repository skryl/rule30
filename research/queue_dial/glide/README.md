# All Penta reports on one public trajectory

[Glide](../../../Rule30/QueueDialGlideResult.lean) removes steering from
[Coast](../coast/README.md). Use the same [trajectory](../../../Rule30/PentaPathMotion.lean)
for every table and every input. Start at the origin. Move east
one cell on every tick except for a one-tick pause on entering
each `2^(j²)` for positive j. This is one stream of ordinary
Rule 30 bits.

[Search](../../../Rule30/QueueDialGlideSearch.lean) reads **two individual
bits per attempted ray**. Neither a ray map nor a simulated queue is
given to the running comparison. The observer still has two
unbounded [widths](../gauge/README.md), the public clock and
a phase pulse. Its timings are data dependent. The pulse carries
the queue in its time relative to the public clock. The theorem
[`clock`](../../../Rule30/QueueDialGlidePath.lean) makes this explicit.
Selecting report commands also uses the Penta calendar. This is
an external reader. A local Rule 30 halt signal remains open.

## Installation and operation

Write B(j) for `2^(j²)`. The trajectory visits the ray with
moving coordinate −j throughout the interval from B(j) through
B(j+1)−1. The [literal patch](../../../Rule30/QueueDialGlideLayout.lean)
is translated west by z, the first multiple of 143 strictly above

```
initial rank + 3 × input length + 3 × longest appendant length + 10.
```

The shift preserves the periodic western phase. Initialization
starts at B(z+1)+1 with the usual two front laps and literal input
writes. Hereafter the receiver needs no displacement parameter.
At a phase pulse t in block j, with current front width H,

1. Read the trajectory at t+4H and t+6H.
2. Advance the pulse by B(j+1)−B(j), the length of the public
   block. If the bits agreed, repeat from there.
3. On disagreement, the head is high exactly when the earlier
   sample equals the period-143 bit `Flare.bit (78−j)`. Add
   eight H for a high, ten H for a low. Multiply H by eight.
   On a high, add the normal rear-width delays for writing the
   current appendant and update the rear width. Rotate the rule.
4. Begin the next command at the new pulse if the two widths
   still differ.

All failed pairs and the final pair are read before the next pulse.
The probe never waits or changes direction in response to data.
Only the dates of the two readings within each block depend on it.

## Why it works

For command n and visited block j = z+d the pulse time is

```
B(j) + 1 + H × (body(current queue) + 2).
```

[Budget](../../../Rule30/QueueDialGlideBudget.lean) proves both readings fit
in the block. It also proves the block origin can be removed from
the orbit time at that ray. The tick-one moving field at depth d
has period dividing `2^(initial rank+d)`, a divisor of B(j).
Thus each comparison sees the same pair of moving rows at one
more cell to the west, even though it physically occurs in a
different block.

[Signal](../../../Rule30/QueueDialGlideSignal.lean) shows the two rows
have a rightmost difference at the tap of rank `log₂ H+1`.
Each successive command's tap lies strictly farther west. The
first inequality is therefore reached after finitely many attempts,
including after arbitrarily many writes. At that tap the samples
compared with the periodic reference give the live bit followed
by its complement. [Cycle](../../../Rule30/QueueDialGlideCycle.lean)
propagates the pulse formula using only this comparison and the
selected appendant.

For every compiled two-counter input a designated high occurs
exactly on termination. All sufficiently late reports are high
on termination, so any cofinal selection of reports suffices
while the observer keeps processing the intervening commands.

## Replay

```sh
lake build Rule30.QueueDialGlideResult
python3 -m research queue_dial_glide
python3 -m unittest discover -s tests -p test_queue_dial_glide.py
```

The [replay](queue_dial_glide.py) uses full integer dates for the
observer and exact period reduction for the simulation. AVX-512
independently checks the reduced cells. It does not run for the
astronomical physical times. The [tests](../../../tests/python/queue_dial/test_queue_dial_glide.py)
also sample the shifted patch directly across two short full periods.

On the small cyclic table `1, 0`, both `01` and `10` reach
the third command with front 8,192, rear 65,536 and rule zero.
The initial bits have all been consumed. Both searches end
in public block 169.

| Input | Pulse offset in block 169 | Raw pair | Generated head |
| --- | ---: | --- | --- |
| `01` | 49,153 | `01` | low |
| `10` | 65,537 | `10` | high |

The paths and widths agree. The pulse offsets differ. This is
also why the hardware question of transporting the pulse matters.
