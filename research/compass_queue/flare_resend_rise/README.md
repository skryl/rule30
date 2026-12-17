# When Rule 30 builds the next Flare entrance

A quiet [Flare port](../flare_port/README.md) can grow a new
receiver 13 cells to the east. Lean proves the following statement
for **every eastern continuation**, including arbitrary data.

Start with a resting entrance at a = 9 + 13n. Look at the seven visits
on ticks 9, 20, 31, 42, 53, 64 and 75. At least one event must happen.

* The gate at a+9 is low on a visit. It has opened.
* A stationary protective shield appears at a+10 on a visit.
* A complete resting entrance at a+13 exists at tick 29 or 40.

[The extension theorem](../../../Rule30/CompassQueueFlareResendRiseResult.lean)
needs both the gate to stay high and the shield to be absent to force
the third case. This says more than matching nine bits. The entire
half-line west of the fresh entrance has the correct Flare phase.
No cells are edited. The 75-tick bound is how far the proof looks
ahead. The new entrance is already present by tick 40.

## Relaying from the new entrance

Apply the same test to the new entrance with its own time origin.
A [chain of k extensions](../../../Rule30/CompassQueueFlareResendRiseChain.lean)
advances 13k sites in 29k to 40k ticks. A first catch there at absolute
time T ends the first pair of zeros at site 2 at T + 30 + 26(n+k).
The [two-phase retry guarantee](../flare_resend_train/README.md)
continues to hold at every such entrance.

[The routing theorem](../../../Rule30/CompassQueueFlareResendRiseRoute.lean)
characterizes the physical alarm for arbitrary east data. There is a
site-2 double zero exactly when a finite chain reaches a gate that
opens in its first seven visits and sees a low data bit on that visit
or a later visit. A shield before opening keeps the installation quiet.
If extensions continue indefinitely, the clock remains intact forever.
An open gate can still wait for data. This proof gives no general rule
making a running queue generate the required low.

## A generated receiver that catches the fourth packet

Install `0x10cee78` at site 9, least significant bit first, with a
blank east. In the independent replay the entrance at 22 is absent
on the first three aligned ticks, 7, 18 and 29. It is present at 40.
The clock at site 2 is never restarted.

| Absolute tick | Event |
| ---: | --- |
| 102, 146, 190 | The new receiver misses three copies of `111101`. |
| 236 | The fourth copy completes and the gate catches it. |
| 262 | The lower receiver catches the return. |
| 292 | The first `00` at site 2 ends. |
| 293 | The first `0011` occurs across −2 through 1. |

This finite replay illustrates the general theorem. It has a blank
east and demonstrates one new entrance. It does not provide a
self-extending transmitter for an arbitrary cyclic tag computation.

## Checks

The [backward calculation](../../../Rule30/CompassQueueFlareResendRise.lean)
tracks 19 cells at a+7 through a+25. At each tick it allows both
eastern neighbors and all western inputs consistent with the waiting
invariant. [Lean checks every block](../../../Rule30/CompassQueueFlareResendRiseCheck.lean)
between proposed intermediate values in the kernel. The
[forward replay](compass_queue_flare_resend_rise.py) independently tracks
26 cells, including the lower boundary. After pruning successful
branches 92 prefixes remain at tick 64 and none at tick 75.

```sh
python3 -m research compass_queue_flare_resend_rise --check
python3 -m research compass_queue_flare_resend_rise --station 13 --backend python
python3 -m unittest discover -s tests -p 'test_compass_queue_flare_resend_rise.py'
lake build Rule30.CompassQueueFlareResendRiseRoute
```
