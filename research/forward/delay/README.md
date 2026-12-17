# Reading Queue with three timers

On [Queue](../../compass_queue/overview/README.md), one sensor moves right or pauses. It
reads the program first. It then uses the **first unequal pair**
of samples in each search. The direction of the change is the
data. Its next wait depends on those readings. There is no tape
copy, accumulated launch time, append reserve, coordinate lookup
or replay of previous samples.

The external controller has three growing timers. At a command
boundary, the program, source step and **current tape length**
completely determine its clock settings. Equal-length tapes with
opposite heads give identical settings and opposite first reports.
The relative position of the sensor depends only on the program
and the step. The timing resources and the initialization measurement
are still external. A fixed local halt pattern remains open.

[Clock](../../../Rule30/ForwardDelayClock.lean) ·
[Boundary states](../../../Rule30/ForwardDelayEvent.lean) ·
[Exact reports](../../../Rule30/ForwardDelay.lean) ·
[Replay](forward_delay.py)

## Setup

The initial rear timer V comes from the dyadic band of the leftmost
one. Its distance W to site −2 satisfies V < W ≤ 2V. This is
[one part](../../compass/span/README.md) of the earlier width measurement.
Only V is retained. At fixed program it has the same value on
every word of the same length. Padding the finite patch with zeros
makes no difference.

The other two timers start at U = P and R = P², with P the strobe
period determined by the program dimensions. The sensor reads each
program bit once on the upper rays. It reaches ray zero by tick
2R+U, the beginning of the first search. Later commands start
one ray below the preceding second contact. A ray is a coordinate
moving right by one site per tick.

## One command

1. Compare the current bit with a second bit 2U ticks later on
   the same ray. Wait another 2U ticks, pausing once to enter the
   next ray. Repeat until the first unequal pair. Latch its first
   bit A and stay on the new ray until the timer signals that
   16R ticks have passed since the search began.
2. After another 2U ticks, perform the same search with separation
   4U in a window of 64R ticks. Latch the first bit B of its first
   unequal pair.

| First change | Second change | Result |
| --- | --- | --- |
| 0 to 1 | Either | Head 1 |
| 1 to 0 | 0 to 1 | Head 0 |
| 1 to 0 | 1 to 0 | Empty |

A marked instruction with a one can be recognized from the first
change alone. Otherwise use the two changes to decide what happens.
An empty report ends the run. Let the selected appendant have
length m and body value D. Both are zero on a zero head.

3. Wait 46R + 6U + DV ticks on a one or 46R + 8U on a zero.
   Advance the cyclic slot. Multiply U by 8, R by 64 and V by 8^m.

All coefficients and choices of multiplier come from a finite
program. [Bell](../../../Rule30/ForwardDelayBell.lean) proves that the first
wall tick ends each search after exactly the required number of
slots. Their counts need never be read as data. R always equals U².
The arbitrary size of each timer still matters.

## Why the waits work

At address j, U = P·2^j and V = P·2^(j+3L) for current tape
length L. The true launch delayed by 2R+U ticks is exactly the
view of the sensor when it begins a search. The invariant identifies
that moment without tracking elapsed time in the controller.

The rightmost difference from an advance of 2U ticks occurs
precisely at tap j+1. The difference stays on this ray at all
subsequent times. The bit returns after 4U ticks, so passing an
earlier ray by spending a whole 4U slot leaves its meaning intact.
The first search sees the actual first pop bit because 2R is
divisible by 4U. The depth bound fits this search in 16R ticks.

The second search begins after 18R + 3U ticks from the true
launch. The corresponding separation is 4U. The second contact
must occur at tap j+2, with period 8U. The delay 18R is divisible
by 8U. This search fits within the next 64R ticks.
[Lane](../../../Rule30/ForwardDelayLane.lean),
[Read](../../../Rule30/ForwardDelayRead.lean) and
[Queue](../../../Rule30/ForwardDelayQueue.lean) verify the two raw contacts.

The searches finish at offset 82R + 3U. The next true launch is
U + DV ticks after the old launch on a one, or 3U on a zero. Its
opening delay is 128R + 8U. Taking the difference gives the two
waits above. [State](../../../Rule30/ForwardDelayState.lean) identifies the
actual new view on the same unedited trajectory.

## Independent replay

```sh
make orbit_fast
python3 -m research forward_delay --direct --verify
python3 -m research forward_delay --rules '1,' --word 1 --events 2 --mark 1 --verify
python3 -m research forward_delay --rules '' --word 10 --events 3 --verify
python3 -m research forward_delay --rules '1,0' --events 4
python3 -m unittest discover -s tests -p 'test_forward_delay.py'
```

On the one-rule appendant 1 with input 1, the first two commands
use 46 physical samples including program loading. Their respective
first contacts occur at ticks 11,328 and 532,032. The second of
these reads a newly appended one.

The marked example reports a generated one at an instruction with
an empty appendant. The native verifier also checks the second
contact pair beginning at tick 75,565,312. In the next example
the third reading detects ordinary emptiness.

The default replay reduces simulation times by proved periods.
`--direct` disables that shortcut. `--verify` checks literal times
with a separate light-cone evolution, including the original
launch probes. The last four-event example uses period reduction
alone because the final search extends beyond a trillion ticks.
