# What if the moving detector remembers its readings?

A fixed finite-state observer watches the **entire moving row** on
every tick. It can use any computable test to decide its next state
or raise an alarm. Only the information retained between ticks must
fit in the finite control. Even with this freedom, eventual alarm
is **decidable** as a function of the input on the following boards.

* [Queue](../../compass_queue/overview/README.md) with any one fixed program.
* The [original Ring](../../compass/ring/README.md).
* [Bell](../../compass_bell/overview/README.md) with **both the program and input varying**.

This rules out a finite-memory filter for Bell's false pulses that
would work on the marked language of a universal source. It also rules
out adding a finite history of observations to the [periodic
clock](../cook_clock/README.md). The limitation is specific to these encodings
and this choice of coordinates.

## How to certify silence

In the moving frame, site i at elapsed time t means physical site
i+t. Every installed input starts at a computable age a of the same
trajectory. On Queue this trajectory depends on the program. On Ring
and Bell it is the [same clock seed](../../watch_head/pilot/README.md).

Take a detector with n live states and one absorbing alarm. A start
is any pair of an age and a live state. For example, a detector that
starts at age 50 and has run 30 ticks sees exactly the same row as one
that starts at age 75 and has run five. If their states agree there,
their futures agree forever.

Choose silent starts whose paths never meet one another. At any
common age after all these starts, they must occupy different live
states. Hence there can be at most n such paths. Keep adding a silent
start disjoint from all the earlier ones as long as possible. The
resulting list contains at most n pairs. Every silent path eventually
meets a listed path.

Given that fixed list, follow a query and the listed paths at equal
master ages. Begin each path at its own starting age. Stop at the
first of two possible events.

1. **The query alarms.** Answer yes.
2. **Its live state matches a listed path.** Answer no. This certifies
   all future ticks. The absorbing alarm rules out a prior hit.

One event must occur, with no assumption about a deadline. The same
list works for every query, including different initial states. The
list's existence is **nonuniform**. There is no claim of an algorithm
to find it given an arbitrary detector. For any fixed detector those
finitely many integers can be hardcoded, which suffices for decidability.
This argument assumes effective observation on the master orbit.

## Where this restriction ends

The detector has no separate access to elapsed time, the original
input or absolute coordinates. A sensor fixed at physical site zero
reads moving site −t. A second cursor can acquire an unbounded offset.
The [two pulse timers](../../forward/pulse/README.md) can preserve information in
their remaining delays. Even a reader that apparently forgets all its
data while waiting for a chosen future date may need an unbounded
timer. These mechanisms fall outside the proof. A different encoding
need not share a common moving trajectory at all.

## Verification

[Path comparison and bound](../../../Rule30/CookMonitor.lean) ·
[Finite list and terminating test](../../../Rule30/CookMonitorSearch.lean) ·
[Queue, Ring and Bell](../../../Rule30/CookMonitorQueue.lean) ·
[Search implementation](cook_monitor.py)

The [tests](../../../tests/python/general/test_cook_monitor.py) compare every two-state
detector on Bell's ray 9 against direct cycle detection, for every
starting phase and state. That particular ray has a known period of
26 ticks. The proof needs no periodicity of the observed rows.

```sh
lake build Rule30.CookMonitorQueue
python3 -m unittest discover -s tests -p test_cook_monitor.py
```
