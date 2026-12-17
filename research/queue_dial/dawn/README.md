# A seven-cell marker in every compiled Penta report window

[Dawn](../../../Rule30/QueueDialDawnResult.lean) uses one fixed spatial
pattern for every two-counter program and input.

```
00?11?00????1
```

Each question mark is an ignored cell. The seven specified bits
span 13 sites starting at the [public moving probe](../glide/README.md).
In a high report window the pattern appears **exactly once in any
68 consecutive ordinary ticks**. It never appears in a low report
window or an earlier rejected window for the same report.

**The receiver still needs an external enable signal.** The
[startup theorem](../../../Rule30/QueueDialDawnWarm.lean) proves every
compiled input shows the pattern before the first command,
including runs that never halt. The exact halting criterion
requires the marker *and* an open late report window. This
does not give an autonomous Rule 30 alarm.

## How to find the windows

Use the fixed 12-periodic west, zero east and finite installation
from [Dusk](../dusk/README.md). Every compiled input starts with
at least eleven zeros. This forces the mask to zero. The installed
patch is simply the input followed by `01`, displaced by a common
length bound z. No mask recovery or slot counting is needed.

Write B(j) for `2^(j²)`. The observer travels east at speed one
except for a one-tick pause upon entering each B(j), for positive j.
It sees site t−j throughout block j. Initialize the [gauge](../gauge/README.md)
pulse at B(z+69), then apply the usual two front laps and literal
input writes. The first search starts 69 cells west of the moving
patch origin.

For command n, starting at zero, call the front width H. At each
attempt the observer tests whether the probe cell differs from the
one 12 sites farther east. This single XOR now serves every command,
including all the ordinary computation between reports.

| Result four laps after the pulse | Result six laps after the pulse | Action |
| --- | --- | --- |
| Low | Low | Try the next ray |
| High | Low | Consume a zero |
| Low | High | Consume a one and write the selected appendant |
| High | High | Impossible |

Both test values hold on **every tick** from the stated instant
through n+28 ticks later, a total of n+29 readings each. Any one
reading in each interval suffices. [Sweep](../../../Rule30/QueueDialDawnSweep.lean)
allows independent delays at every probe. Only the tests change
with those delays. The pulse phase is carried forward separately.

Advance the pulse by the length of the public block on every try.
At a decision add the usual pop and write delays and update the
widths and rule. The controller keeps two unbounded widths and
uses a public clock. Its pulse phase relative to that clock still
encodes the queue. [Path](../../../Rule30/QueueDialDawnPath.lean) proves
the updates for every command.

## Why the spatial marker works

The [moving front](../../../Rule30/QueueDialDawnDual.lean) puts a single
rightmost change under the selected probe on exactly one of the
two plateaus. Every earlier probe sees the ordinary western field.
The selected ray's eastern neighbors still follow that field.
This holds for the full n+29 ticks because there is sufficient
space before any influence from the finite header can arrive.

On the high plateau, the leftmost cell is complemented relative to
the ordinary field. The other twelve cells form one of twelve
rotations of a 68-step cycle. The [finite check](../../../Rule30/QueueDialDawnGlyph.lean)
gives the marker residues for the twelve possible rotations.

```
43  39  37  40  38  13  9  5  3  6  4  47
```

On a low plateau the cells at offsets 0 and 12 are equal, ruling
out the pattern immediately. [Plate](../../../Rule30/QueueDialDawnPlate.lean)
and [Train](../../../Rule30/QueueDialDawnTrain.lean) transfer the finite
check to actual Rule 30 windows for unbounded inputs and commands.

## Halting and the remaining gap

The [enable predicate](../../../Rule30/QueueDialDawnWindow.lean) opens
the late interval on every attempted ray of a report command.
It asks only whether all preceding attempts were quiet. It does
not know which candidate will succeed. The earliest report
command is at least 15,803, so every report window is long
enough for the full 68-tick test.

[`Compiled.detected`](../../../Rule30/QueueDialDawnResult.lean) proves
that an enabled occurrence exists exactly when the two-counter
source terminates. The observer can lose arbitrarily many reports
provided the retained ones remain cofinal. It can also use any
68 consecutive ticks within each late interval. The intermediate
commands must still be processed.

The concrete startup collision occurs at B(z+14)+6. Its local
word is `0011100011011`. The open problem is to generate the
enable signal physically, or to find a criterion that remains
sound without it. Suppressing just this first collision would
leave the other unscheduled times unchecked.

## Checks

```sh
lake build Rule30.QueueDialDawnWarm
python3 -m research queue_dial_dawn
python3 -m research queue_dial_dusk
python3 -m unittest discover -s tests -p test_queue_dial_dawn.py
python3 -m unittest discover -s tests -p test_queue_dial_dusk.py
```

The [Dawn replay](queue_dial_dawn.py) independently samples all
24 local windows for 204 ticks using the native runner, and checks
the exact startup cone. It uses local reductions. Direct simulation
through the full astronomical report dates is infeasible. The [Dusk replay](../dusk/queue_dial_dusk.py)
checks initial patches, the 34-tick relation, the 68-step orbit,
low-rank taps and the two generated families on the source model.
The infinitely many deep appointments are proved in Lean.
