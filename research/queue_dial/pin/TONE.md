# A one-cell alarm on a scheduled moving line

A single raw 1 at a scheduled visit means the queue is empty. A 0
means continue. Only the continuing branch takes a second sample,
farther along the same line, to learn the head bit. The two samples
play distinct roles. **The visit schedule remains external.**

The first alarm cell is always site −2 at tick 2, for every input and
program. On continuation, site 0 at tick 4 gives the head. The input,
rear scale and nominal schedule are those of [Pin](README.md).

## Derivation

At command n put H = 8ⁿ and j = 3n. Use only the second offset of Pin,
D(j+2) sites behind the easternmost one. The offset depends only on n.
On the reference single-cell orbit, write E(k) for the bit there at
age 2Hk. By [Cycle](../../../Rule30/QueueDialPinToneCycle.lean),

```
E(0) = 0
E(k+2) = 1 − E(k)
```

Choose d = 1 if E(1) = 1 and d = 2 otherwise. Starting at d the
sequence repeats `1100`. The alarm is sampled 2H(2−d) ticks before
the nominal Pin visit. The reference age at this actual visit is
2H(d+B(v)/2), where v is the current queue. Its three possible
residues in the cycle explain both readings.

| Current queue | B(v)/2 mod 4 | Alarm | Data one interval later |
| --- | ---: | ---: | ---: |
| Empty | 0 | 1 | Skipped |
| Starts in zero | 2 | 0 | 0 |
| Starts in one | 3 | 0 | 1 |

[Ray](../../../Rule30/QueueDialPinToneRay.lean) transfers this table
to ordinary Rule 30 cells on the actual seeded row. Only on a 0 do
we wait 2H ticks, moving one cell east per tick, to read data.
[Step](../../../Rule30/QueueDialPinToneStep.lean) proves each data
read precedes the next scheduled visit. It proves equivalence of
the two schedules without assuming that the machine halts.

## What is proved

[Result](../../../Rule30/QueueDialPinToneResult.lean) gives a unique
command and tick for a positive alarm whenever the queue empties.
For the fixed source and compiled inputs it gives an equivalence
with two-counter machine termination. The external source result
and limitations of the seed are described in [Pin](README.md).

The timing can depend on earlier data readings. The observer also
computes D and d and keeps unbounded timing information. A simulator
must arm the alarm at the correct visits. For example, on the
never-empty word `1` with appendant `1`, the first offset shows a
1 at tick 6. This is outside the schedule.

## Replay

On input `1` with cyclic appendants `01`, empty, empty, the
[forward replay](queue_dial_pin_tone.py) obtains the following trace.
Coordinates are written as (tick, site).

| Visit | Alarm cell | Raw alarm | Data cell | Head |
| --- | --- | ---: | --- | --- |
| 0 | (2, −2) | 0 | (4, 0) | 1 |
| 1 | (426, 417) | 0 | (442, 433) | 0 |
| 2 | (506, 482) | 0 | (634, 610) | 1 |
| 3 | (2042, 2013) | 1 | Skipped | Empty |

```sh
lake build Rule30.QueueDialPinToneResult
make orbit_fast
python3 -m research.queue_dial.pin.queue_dial_pin_tone
python3 -m unittest tests.python.queue_dial.test_queue_dial_pin_tone
```
