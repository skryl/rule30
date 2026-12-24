# A continuous two-cell probe on the original queue schedule

One moving probe can read each binary head from a Rule 30 row. It
keeps its position across commands and needs at most two neighboring
cells per tick. The last sample occurs exactly eight front widths
after the command starts. Its date is independent of where and when
the probe first met a discrepancy.

[Gauge](../gauge/README.md) compares two scans on single ticks.
[Skate](../skate/README.md) launches two travelling probes.
[Coast](../coast/README.md) follows one cell continuously with an
extra 63H² ticks per command. Here a second cell lets one continuous
probe keep the original Gauge dates.

**The observer remains external.** Rule 30 evolves autonomously.
The observer chooses its motion, times the reads and compares two
unbounded widths to recognize exhaustion. Its position can depend on
previous answers. The absolute date carries the queue encoding.
These results give no intrinsic Rule 30 halt signal.

## Read the head

Use the [literal seed](../bearing/README.md) with the 143-cell Flare
background to the west, then `10`, the input, the rectangular program
table, a final `1` and zeros to the east. At tick t write the probe's
right-hand site as t−1−2z. Start at site −1 at tick zero. Move east
one site per tick until a search begins.

Let T be a live command's starting tick and H its front width.

1. At T+4H, start comparing each pair from right to left. On search
   tick s, starting at zero, expect Flare bits at phases
   77−2z+38s and 76−2z+38s, where z is the value at the start.
   If both match, move one site west and repeat.
2. At the first difference remember just the side, choosing the right
   cell if both differ. Resume moving east on that step. The pair
   now stays at displacement z′ = z+s.
3. At T+8H read the selected cell. Use phase 77−2z′ on the right
   or 76−2z′ on the left. **A match means high.** Keep the pair
   for the next command.

[Scan](../../../Rule30/QueueDialChaseScan.lean) uses the moving-frame
Rule 30 update. A rightmost difference persists on its ray. The
two search cells at step s depend only on initial sites west of the
seam, so the periodic comparison is valid. [Echo](../../../Rule30/QueueDialChaseEcho.lean)
identifies two possible first differences. At H = 2^r the low
alternative is the tap of rank r+1, the high alternative the tap of
rank r+2. In the four widths between search launch and echo the low
tap preserves the discrepancy and the high tap flips it. Both fit in
the search interval. The rank increases by three on deletion, so
the inherited pair still lies far enough east for the next search.

[Trip](../../../Rule30/QueueDialChaseTrip.lean) proves the ordinary
trajectory has speed one east or west at every tick on nonempty
inputs. [Physical](../../../Rule30/QueueDialChasePhysical.lean)
places every attempted comparison and its echo on this trajectory.
There are at most 4H pair samples and one single-cell sample for each
live command. No full row, previous score, elapsed time since contact
or table of tap addresses is needed. The formula uses z to describe
the physical position. A moving probe can update z modulo 143 by one
on a west step and keep it unchanged on an east step.

## External timing and exhaustion

The reader retains the finite rule phase, two unbounded widths H and
R and a lap timer. They follow the [Gauge rules](../../../Rule30/QueueDialGaugeLap.lean).

* Initialize H and R to 2^r, where r is one plus the total input and
  encoded table length. From tick one spend 2H ticks, then append
  the initial bits using the rear timing below.
* Equal widths signal exhaustion. Otherwise read the head. A high
  takes 8H ticks in all and calls the current appendant. A low takes
  10H ticks and skips it. Multiply H by eight and rotate the phase.
* Appending a zero costs 4R ticks and a one costs 6R. Multiply R by
  eight after each appended bit. These operations change the observation
  schedule. They never edit a cell.

For command n with queue v the [path theorem](../../../Rule30/QueueDialChasePath.lean)
gives H = 2^(r+3n), R = H · 8^length(v) and T = 1+H · (body(v)+2).
The empty word has body zero and a leading bit b contributes
4+2b plus eight times the body's remaining value. The reader does
not need to calculate this date from v. Measuring absolute time
would reveal more information than the retained widths.

[Result](../../../Rule30/QueueDialChaseResult.lean) applies the width
test to the [fixed Penta source](../../penta/overview/README.md).
The observer reaches equal widths exactly when the compiled CM2
instance terminates. The external source theorem is
[Dudenhefner, FSCD 2022, Definition 2 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
This test requires no separate report calendar. On the distinct
original Bobbin table it also transfers the existing arithmetic
branch and its stopping and nonstopping families. The computational
power of that original table remains open.

## Can the same field supply the delay?

After the first command there is a separate way to time both 4H
waits. Keep the previous selected ray a. Compare the inclusive
moving interval from a through the final seed sentinel with its
tick-one value. A positive return of this entire strip occurs every
H ticks after a previous high and every H/2 after a previous low.
Count four or eight returns to start the scan. Repeat the count to
take the echo. [Ticks](../../../Rule30/QueueDialChaseTicks.lean) proves
that these triggers give exactly the same read, including the next
probe position.

This option costs an unbounded strip comparison on each intervening
tick. The old ray must remain available while the probe moves on.
It only replaces the two waits used for reading. Setup, the extra
2H ticks on a low, rear timing, updates and exhaustion still require
external operations.

[Early](../../../Rule30/QueueDialChaseEarly.lean) proves a specific
obstruction to shrinking this timer. Take any fixed width to the
east of a and any number m of false matches. On one fixed compiled
infinite Penta run there is a command where this window returns
to the template at offsets 143, 286, …, 143m. The full strip fails
every one of those tests. The local cone still sees the unperturbed
periodic west. The obstruction applies to these truncated equality
tests and leaves other local signals open.

## Replay

```sh
lake build Rule30.QueueDialChaseResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_chase
python3 -m research.queue_dial.chase.queue_dial_chase
```

The finite replay samples the literal seed with the native runner.
On the small table `1`, `0` the third commands have identical widths
H = 8,192 and R = 65,536 and the same phase. They read generated data.

| Input | Initial z on command three | Selected ray | Echo tick | Head |
|---|---:|---:|---:|---|
| 01 | 9 | −26 | 114,689 | low |
| 10 | 8 | −27 | 131,073 | high |

The observer positions and dates differ in these examples. The tests
also check both possible sides and every offset of several small
synthetic search intervals. The tests check every tick of the return timer on small cases and
illustrate premature local matches deep in the periodic west. The
general claims use Lean.
