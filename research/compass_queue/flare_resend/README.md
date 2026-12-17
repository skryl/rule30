# Resend

A moving Queue copies a high while a stationary Flare station waits. The
first low on its data input reaches a closed gate. The second reaches an
open gate. This takes one unmodified Rule 30 run. A separate diagnostic
shows the second arrival depends on the generated Queue head.

## What runs

Place a 25-bit patch at a = 9 + 13n, least significant bit first. The
western background at i < a is Flare bit 47 + i − a, modulo 143. The
eastern tail is zero. The two patches differ at exactly one cell, a+20.
Both carry the same one-rule Queue program, which appends `1` if it
consumes `1` and appends nothing on `0`. The unique phase marks a high.

| Input | Patch | Source behavior | Site 2 |
| --- | --- | --- | --- |
| 0 | `0x1ce1c78` | Becomes empty in one step | Perfect 11-tick heartbeat forever |
| 1 | `0x1de1c78` | Regenerates a high on every move | First missing high at 534 + 26n |

The [source proof](../../../Rule30/CompassQueueFlareResendSource.lean) locates
the repeated heads on the physical orbit at ticks 14(8ⁱ − 1). The Queue
reader uses moving locations and a schedule. On the high run its first
two heads are at (0, a+20) and (98, a+113). The second cell at tick 98
equals the original input bit on **both** initializations. On the low
run this cell is a comparison probe only, since there is no second head.

## How the station catches a retry

At n = 0, sites 3 and 6 both low qualify a contact. Site 19 low is data
arrival, and site 18 low opens the gate. These four cells implement
[Port](../flare_port/README.md). For general n, shift all four sites
by 13n. The final observer always watches site 2 for two consecutive zeros.

| Tick | Event on the high run |
| ---: | --- |
| 0 | Input high at site 29 |
| 20 | First qualified low at 19. Site 18 is high, so it misses |
| 22 | The same nine receiver cells are back in their resting state |
| 31 | Site 18 is low and site 19 is high. The gate is open |
| 98 | Generated high at site 122 |
| 504 | Second qualified low at 19. Site 18 is still low, so the station catches it |
| 534 | First `00` completes at site 2 |
| 535 | First `0011` across sites −2 through 1 |

There are no other qualified data lows through tick 504. The
[open-gate invariant](../../../Rule30/CompassQueueFlareResendWindow.lean)
applies to **any** resting row. Once an open gate is observed at a
qualified time before a catch, it stays open at every qualified time up
to and including the next arrival. No upper-tail assumption or waiting
limit enters this statement. A seven-cell induction starts with packed
values 34 or 98 at a+5 and allows both upper neighbors on each tick.
After eleven ticks the values are 2, 34, 66 or 98. All have the gate
low. Those with data high return to the initial set. Consequently a
single further qualified low, however late, suffices to break the
heartbeat. The [result](../../../Rule30/CompassQueueFlareResendResult.lean) also
proves there is no qualified data arrival at all on the zero run.

The [diagnostic](../../../Rule30/CompassQueueFlareResendEdit.lean) flips just
the generated high at tick 98, site 122, after the miss. The edit
invalidates every active high-head parse at that launch. It removes
the tick-504 contact, and the receiver is still resting at tick 506.
The next low now arrives at tick 537 and the first `00` ends at tick
567. This is a delay of 33 ticks. A later alarm remains possible after
that edit. The edited row is outside the two ordinary inputs.

## Scope

This gives a sticky marked-one source, a physical miss, a rearmed
receiver and a generated, causally effective retry. The receiver does
not consult the moving reader. The retry theorem still requires a
qualified arrival. The argument supplies it for this one-rule example.
It gives no guarantee that an arbitrary program will start the
repeater when its queue empties, or that successive generated heads
will keep reaching the station on more general rows. Here the empty
queue is the silent case. Universality remains open.

## Replay

```sh
make orbit_fast
python -m research compass_queue_flare_resend
python -m research compass_queue_flare_resend --station 13
python -m unittest discover -s tests -p test_compass_queue_flare_resend.py
lake build Rule30.CompassQueueFlareResendResult
```

The [simulator](compass_queue_flare_resend.py) checks the raw fixed
windows on every tick through 882 + 26n. It uses the compiled runner
when available. Infinite claims use Lean. The [installation](../../../Rule30/CompassQueueFlareResend.lean),
[trace checker](../../../Rule30/CompassQueueFlareResendScan.lean) and
[ordinary timing proof](../../../Rule30/CompassQueueFlareResendPulse.lean)
give the remaining details.
