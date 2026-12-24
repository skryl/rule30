# Queue timing with three marked depths and one walking marker

One external scan of the current row gives the first difference from the
moving initial patch. The controller retains three comparison locations
and one walking marker. It uses no array of stored values. On a high,
the walk can still hold the entire queue in its distance from home.

[Arc.exact, once and fixed](../../../Rule30/QueueDialArcResult.lean)
prove one report at ordinary tick `4·8ⁿ` when the first empty queue
comes at command n. If the queue never empties, there is no report.
This includes the [fixed five-rule compilation](../../penta/overview/).
The inputs are the same three highs as [Anchor](../anchor/). The
[Glint](../glint/) command starts are unchanged. The verdict now comes
on the first positive return after each command starts.

## A single scan

At each positive tick compare the moving row from the east end toward
the west with the initial bits in the same moving coordinates. Stop at
the first difference. Write D for this depth. The initial reference
has only three high cells. A mark q pulses when D ≥ q.

* Retain the deepest previous difference. A strictly deeper D is a
  **record**. This works with the [single-register update](../../../Rule30/QueueDialArcPeak.lean).
* Keep the preceding command's depth q. Start with q = 0.
* At a new command remember the current D as z and whether it was
  a record. Wait for z to pulse again. Count q pulses after entry
  through that tick, including that last pulse.

[Ray](../../../Rule30/QueueDialArcRay.lean) and
[Meter](../../../Rule30/QueueDialArcMeter.lean) prove the following table.
The low column includes empty. A record in this column is the exact
halt test. A record in the high column means a single high remains.

| Previous command | Low or empty | High |
|---|---:|---:|
| Start or high | 2 | 8 |
| Low | 8 | 32 |

Retain z as the new q. A high has now finished deleting its head. On a
live low, wait four more positive pulses of this mark. Issue appends
only on a high. Rotate the table and start the next command on the
same row as the last operation's completion.

For the proof, H = 8ⁿ. The old period is H, or H/4 after a low.
The new period is 8H on a high and 2H otherwise. Thus actual prefix
returns produce the ratios and the deletion times 8H and 10H.

## Appending with one external walk

Start the marker at J, the left end of the original patch. Walk west
one site per tick. At the selected record reverse and move east one
site per tick. Stop at J. A reversal at the launch tick gives an
immediate return. The position always lies from J−t through J at tick t.

When writing to a live queue, count records starting **on** the launch
tick. Turn at the first record for a high or second for a low. On
return start another trip, reversing at the third record overall.
When writing to an empty tail, count records **strictly after** entry.
A low takes one trip reversing at the first such record. A high only
waits for the second record. All subsequent writes begin on a live queue.

[Mirror](../../../Rule30/QueueDialArcMirror.lean) identifies a walk
from tick S turning at tick T with return at 2T−S.
[Append](../../../Rule30/QueueDialArcAppend.lean) proves the whole
write. If R is the rear width then the three live records are at
R, 2R and 4R. The completion tick is S+4R or S+6R.

## What still happens outside Rule 30

One scan may extend arbitrarily far. The external controller uses the
same row's result to reverse a distant marker immediately. It stores
depths, follows the table and leaves all Rule 30 cells unchanged.
Comparisons among the D values have the **same order on every input**.
The opening selects the initial phase.

[Memory](../../../Rule30/QueueDialArcMemory.lean) makes the cost of
this simplification explicit. At the second reversal of a live append
the walk is S sites west of J for a low or S+2R sites west for a high.
For a fixed step, length and appended bit, equal positions force equal
queues. A single external distance therefore has the information
capacity of the saved word in Glint. An intrinsic Rule 30 halt event
remains open.

## Replay

```sh
lake build Rule30.QueueDialArcResult
python3 -m unittest -v tests.python.queue_dial.test_queue_dial_arc
python3 -m research.queue_dial.arc.queue_dial_arc
```

The replay exposes only the current row to the controller. A separate
cyclic tag run checks the answers afterward. At translation −37 and
initial word `1`, the first high is read at tick 16. Every row of the
following examples is checked against the native runner.

| Rules | Later readings | Furthest walk | Rows |
|---|---|---:|---:|
| 0 | Low at 64, empty at 256 | 16 | 257 |
| 01, ε, ε | Low at 448, high at 1024, empty at 2048 | 176 | 2,049 |
| 10, ε, ε | High at 384, low at 512, empty at 2048 | 64 | 2,049 |
| 1 | High at 128, 1024 and 8192 | 0 | 8,193 |
