# A stationary alarm driven by an evolving right half-row

A fixed Rule 30 controller samples the current seven cells at sites 1
through 7 every 373 ticks. The sampled value directs a physical branch,
gets written to site −24, and enters a gate. A positive-speed register
carries the gate output back to the sampling site. The right half-row
keeps evolving throughout. An ordinary fixed detector watches every
tick and reports precisely the positive samples.

The controller can operate in two modes.

* In **latch mode** the first positive sample makes every later sample
  positive. All decisions up to the first hit still use the evolving row.
* In **rescan mode** the controller returns a zero register after every
  read. The next decision still depends on the current seven cells.

For each mode the controller has one fixed ultimately periodic left
half-row. Sites 1 through 4 initially read 1010 and the input begins
at 5, followed by zeros. Every statement about the rounds also works
for an arbitrary right exterior satisfying the starting register
condition. The right exterior is part of the initial row.

## Replay

Run `python3 -m research sensor_orbit` and `python3 -m research sensor_orbit --rescan`.
Both use input `0100100000101010001`, in increasing site order.
In the first twenty rounds the two simulated sample streams are

    latch    00000000000000111111
    rescan   01100000010101111100

The first simulation reports at tick 5228 and every 373 ticks after
that through the replay horizon. The second reports at ticks 379,
752, 3363, 4109, 4855, 5228, 5601, 5974 and 6347. The script checks
all intervening ticks as well as the register trajectories.

## The physical circuit

Put t=373n and read the current cells 1 through 7, low bit first.
Let q be zero for values 19, 37, 51, 69, 83, 101, 115 and one for
every other value. The first sample is cell 5 OR (NOR of 6 and 7).

| Tick | Site or region | Exact behavior |
| ---: | --- | --- |
| t+6 | 1 | q |
| t+22 | −11 | complement of q in the incoming register |
| t+36 | −19 or −11 | [Left path](../fork_loop/README.md) for q=1 or right path for q=0 |
| t+46 | −28 and −24 | gate bit a and the restored q |
| t+55+10i | −31+i, for 0 ≤ i < 32 | a AND q |
| t+373 | 0 | origin of the next outgoing register with data a AND q |

The gate bit a is one in latch mode and zero in rescan mode. The
[raw reader](../../../Rule30/RawSensor.lean) operates on an unrestricted site.
Six preparatory ticks place the desired bit at that site. The reader
copies its complement into the incoming register without requiring
any specific data farther right. In latch mode a one returned by
the carrier forces a one at the next sample.

## Why the detector cannot report between samples

The detector checks the 381 cells from −379 through 1. At every tick
t+6 the first 380 of these cells have the same controller word and
the last cell is q. The inside of the controller word evolves so it
cannot match itself again after any delay from 1 through 186, even
for arbitrary left and right exteriors. Every tick is within 186 of
a nominal sampling tick. This rules out early and late matches.

`Rule30.Sensor.Ready.reports` gives the exact criterion at all ticks.
`Ready.persistent` proves permanent reporting every 373 ticks after
any hit in latch mode. `Ready.paths` and `Ready.loop` give the branch,
gate and carrier results. `has_encoding` proves the fixed-tail encoder.
Import `Rule30.SensorAlarm` for these results.

The alarm is controlled by a specific word predicate in the evolving
Rule 30 row. Relating that predicate to a universal machine's halting
state remains open. The examples do not imply arbitrarily long first
hit times or a nonperiodic sequence of decisions.

## A recurrence for the whole right side

`Rule30.SensorWords` adds a natural-number representation. Put the bits
of sites 1, 2, ... in increasing bit positions of s. This works whenever
only finitely many ones lie on that side. Prepend the same 373 controller
bits before each pass and apply `x ^ ((x >> 1) | (x >> 2))` 373 times.
`Ready.words` proves that the resulting integer stores the entire new
right half-row. `Ready.evaluate` recovers the next decision from its
bottom seven bits. No horizon or periodicity bound is imposed on s.
