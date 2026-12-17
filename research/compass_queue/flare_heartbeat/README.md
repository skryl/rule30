# A local oscillator that breaks on a mark

Use one physical cell. Site 0 is the origin. Site **2** is two
places to the right, or the center column if the whole installation
is translated left by two. Read it every tick, including tick 0.

This column is vertical and fixed for all input widths. The
[two-counter clock](../../double_relay/watch_beat/README.md) and
[compact Queue receiver](../../watch_head_canal/near/README.md) give identical
traces on negative inputs. [Maple](../../hidden_tile/maple/README.md) shows
how a generated result can select the next job before a break.

The waiting trace is a rotation of the eleven bits
`01111011111`. The same cell provides both the clock and its check.
Store the previous eleven samples. As soon as the current bit
differs from the one eleven ticks earlier, report a break.

```python
delay = [None]*11
for t, bit in enumerate(column_two):
    old = delay[t % 11]
    if old is not None and old != bit:
        return t
    delay[t % 11] = bit
```

The index in this circular buffer just implements a delay. No
predicted phase, launch date or tag execution is supplied. An even
smaller implementation remembers [only the previous bit](../flare_column/README.md).
On these receivers the first pair of consecutive zeros ends at
the first missing high.

## Two runs of the same tag program

[Panel](../flare_panel/README.md) takes any finite binary tape.
It cycles through the appendants `1, 1, 01`, appending only on
a one. A one in the middle phase is the mark.

* On `10` the first marked command is number 4, counting from zero.
  It consumes a generated one. On tick 314, site 2 still reads 1.
  On tick 325 the same cell reads 0 instead. The detector sees
  the first disagreement. Its two most recent samples are 00.
  The spatial alarm 0011 follows on tick 326.
* On `0011` the source keeps executing. Site 2 repeats the
  eleven-bit word forever.
* On an empty tape the oscillator also continues forever. It
  monitors the designated mark. It does not count commands or
  indicate whether the queue has work left.

## Scope

For any armed Flare receiver at index n, [Heartbeat.clock](../../../Rule30/CompassQueueFlareHeartbeat.lean)
gives the exact trace through the first mismatch. If the spatial
0011 first occurs at A then the actual column through A−2 agrees
with the initial oscillation. At A−1 the expected one is zero.
The mismatch occurs exactly one tick before that first spatial
report. No constraint is imposed on repetitions after the break.

[Heartbeat.rhythm](../../../Rule30/CompassQueueFlareHeartbeatPrograms.lean)
gives the least positive period 11 and the initial rotation 7n
modulo 11 when there is no spatial alarm. The same file proves
the tag equivalences for Panel, [Cut](../flare_cut/README.md)
and [Grove](../flare_grove/README.md). A first Panel mark at
command 3k+1 gives the first break at tick 39+286k.

This design avoids guessing how long a live command might take.
The oscillator continues independently throughout a wait. The
open problem is getting a true terminal event from an unrestricted
tag calculation to that oscillator at an unknown date. [Drain](../../general/drain/README.md)
can provide a suitable terminal event in the tag system.

```sh
lake build Rule30.CompassQueueFlareHeartbeatPrograms
make orbit_fast
python3 -m research compass_queue_flare_column panel 10
python3 -m research compass_queue_flare_column panel 0011
python3 -m research compass_queue_flare_column grove 0001
python3 -m unittest discover -s tests -p test_compass_queue_flare_column.py
```
