# How far can a 58-tick counter change its carrier?

A possible next step for the [rounded counter](CARRIER29_RIM_ADJUST.md)
would be to carry the corrected count back to the original 29-tick
input. This study tests one restriction on that idea. Start with the
standard 58-tick output of the [divider](CARRIER29_RIM.md). Require
every intervening ray to repeat after 58 ticks while waiting for
the active pulse.

The [Lean theorem](../../../Rule30/LampStopCarrier29RailLockTheorem.lean)
proves that exactly one continuation in this class extends indefinitely,
the existing 293-ray carrier. There is a long finite alternative. It changes ray 132 and
still passes the return test through ray 883. At ray 884 the return
fails.

## What Lean checks

The [periodic row](../../../Rule30/LampStopCarrier29RailLockWave.lean)
has spatial period 16,994. At tick `t`, ray `m` means physical site
`t−m`, with the input taken at rays 0 and −1. The
[finite patch](../../../Rule30/LampStopCarrier29RailLockWitness.lean)
leaves the row unchanged outside sites −883 through −1. Lean proves
three facts about the resulting ordinary Rule 30 orbit.

* The input is the same 58-tick signal forever.
* At every tick, each ray from 1 through 883 agrees with itself
  58 ticks later.
* At ray 884 the actual values at ticks 0 and 58 differ.

The [certificate](../../../Rule30/LampStopCarrier29RailLockCheck8.lean)
and [induction](../../../Rule30/LampStopCarrier29RailLockRigid.lean)
give a matching upper bound. It applies to an arbitrary initial row.
The [finite-window version](../../../Rule30/LampStopCarrier29RailLockWindow.lean)
only assumes the prescribed input on ticks 0 through 57. A ray passes
when it has the same bit at ticks 0 and 58 in the moving coordinates.

* If the first 884 rays pass, the initial bits on the first 293
  are forced. The example at 883 makes this threshold exact.
* If the first `w` rays pass, no output at the end of the strip
  can have two identical 29-tick halves. This includes the final
  boundary even if the following ray fails.
* With at least `m+883` passing rays, every bit on ray `m` is
  fixed throughout ticks 0 through 57. A permanent input and a
  return on every ray force the entire western orbit at all times.

Here a boundary reports a bit and its OR with the eastern neighbor.
An isolated bit could have a shorter period than this pair.

## Why the search is finite

At a given tick let `c` be the current bit, `r` its eastern neighbor
and `s` the next bit to the west. In the moving coordinates above
Rule 30 gives

~~~text
next value of s = s XOR (c OR r)
~~~

The incoming boundary supplies `c` and `c OR r`. Each of the two
initial choices for `s` therefore determines all 58 ticks and the
next boundary `(s, s OR c)`. An odd number of toggles rules out
a return. The [Lean transition](../../../Rule30/LampStopCarrier29RailLockFrame.lean)
proves this calculation directly on physical cells.

The scalar program visits 103,817 extendible boundaries up to temporal
rotation. At depth 293 the original boundary returns with a shift of
nine ticks. The only other match joins two paths at depths 495 and
803 with a relative shift of 32. Both of those paths end. A separate
search tries every first departure from the standard carrier and
expands both continuations without identifying rotations. It checks
the endpoint of every terminating path for a 29-tick boundary too.

A design that lets an intermediate column acquire a longer period
lies outside this test. A different incoming clock or a transition
during the active pulse is also outside its scope. The count itself
can still be unbounded.

## Replay

~~~sh
make orbit_fast
python3 -m research.general.lamp_stop.carrier29_rail_lock --graph
RULE30_RAIL_LOCK=1 python3 -m unittest tests.python.general.test_lamp_stop_carrier29_rail_lock
lake build Rule30.LampStopCarrier29RailLockTheorem
~~~

The tests use both the scalar cone and the accelerated runner on
the same finite patch. They also check that the periodic control
row continues to return at ray 884.
