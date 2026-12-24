# Starting the queue reader with one ordinary Rule 30 cell

Watch site zero, beginning at tick zero. Its **first one** opens the
[Pin row](../pin/README.md) and starts the external rear clock. The
reader receives neither an input word nor an initial length. The table
is fixed for all compiled machines. Four ticks after the crossing it
reads the first command.

[Result](../../../Rule30/QueueDialBeaconResult.lean) proves exact
scheduled exhaustion for the fixed five-appendant CM2 compiler.
The first crossing is a physical startup signal, common to all
inputs. The **halt** report still needs the externally scheduled moving
contacts. A growing front gauge, random access to those contacts, and
an external reflecting lane with unbounded reach remain. The proof
does not provide a bounded-speed return wire from the taps or an
intrinsic halt detector.

## Installation

Let B = body(w), R = 8^length(w), D = floor(R/2). Start with one
isolated one on blanks. Compute B − D ticks of its evolution, then
translate the resulting finite patch so that its rightmost one lies
at −D. This only uses the input word. The source machine need never
be run during installation.

* [Seed](../../../Rule30/QueueDialBeaconSeed.lean) proves B ≥ D.
  The patch length is 2(B − D) + 1 ≤ R. Both backgrounds are blank.
  The absolute position forms part of the injective encoding.
* [Signal](../../../Rule30/QueueDialBeaconSignal.lean) proves that
  every tick before D is dark at site zero, tick D is high, and the
  entire row at D equals the required Pin seed. The argument works
  for any delay from zero to B. At delay B the finite patch would be
  just one bit at −B. Choosing D instead exposes the rear scale.

Input `0` places a single one at −4, while empty input places one at
zero. Empty input therefore triggers immediately, reads the scheduled
halt pair at tick four, and never issues a rear request.

## Rear timing from the trigger

At ordinary tick zero release a half-speed marker in a separate
external lane. On the crossing, chase it at one site per tick. At
first contact leave a stationary reflector. [Wall](../../../Rule30/QueueDialBeaconWall.lean)
proves this happens at tick 2D at distance D. A request sent on the
trigger itself would reach the reflector exactly when it comes into
existence. Each positive-input round trip lasts 2D = R ticks.

[Rear](../../../Rule30/QueueDialBeaconRear.lean) sustains the clock
through every generated symbol. For a zero, send a new half-speed
marker at the start of the append. Chase it on the fourth return
from the current wall. For a one, send a marker at speed 2/5 and
chase on the sixth return. With the current reflector at distance a,
the chase departs after 8a or 12a ticks respectively. In both cases
first contact is another 8a ticks later at distance 8a. The next
request can depart at the same instant as that chase.

The motion proof and replay use local contact and reflection on the
external lane. They leave the Rule 30 row unchanged. The distances
in the proof describe signal positions. A separate front clock still
selects a pop delay of 22 or 24 front widths, according to the head.
[Path](../../../Rule30/QueueDialBeaconPath.lean) relates this protocol
to Pin's original appointment times, measured from the crossing.

## Checks

```sh
lake build Rule30.QueueDialBeaconResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_beacon
python3 -m research.queue_dial.beacon.queue_dial_beacon
```

The forward replay advances the field and markers one ordinary tick
at a time. The native orbit runner checks every startup bit, the
entire finite support at the crossing and every requested raw tap.
An independent cyclic tag interpreter verifies the chronology.

With program `01, ε, ε` and input `1`, the startup pulse arrives at
tick 4. The first high at tick 8 appends two bits. The generated low
and high appear at 446 and 638. The scheduled pair 01 reports
exhaustion at tick 2,046.
