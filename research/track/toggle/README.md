# A nearest-neighbor sender with a toggle at the first low

The [sender](../../../Rule30/TrackToggleDevice.lean) for [Stack](../stack/README.md)
can be a single synchronous finite-state cellular automaton. Every site
uses the same three-cell rule. A scan now finishes at the first low,
takes one stored bit and flips it. There is no search for a deeper
mark, no table of offsets and no calibration pass.

**The extra state is external.** One component of each site evolves
by ordinary binary Rule 30 and never receives feedback from the others.
The remaining components implement the sender. Stack still supplies an
external receiver and final report. This construction does not implement
the extra components in Rule 30.

## Local initialization and update

The initial binary row is the [Stripe](../stripe/README.md) alternating
interval from −L to zero, surrounded by blanks. No coordinates or
lengths are given to the sender. Each site reads its own bit and its two
neighbors. The centers of `001` and `100` are marked. On the first tick
the first marker moves one cell east to tag the outlet at −L and start
a moving source. The second moves one cell west to arm site zero.
When site zero first goes low, it releases a single westbound boot
pulse. The outlet remains stationary.

A source and two toggle bits per site move one position east on each
tick. Each toggle begins low. A four-state field moves west. It is
empty, scanning, carrying zero or carrying one. The source starts a new
scan every tick. All scans run at once.

* On the first step inspect only the raw bit directly under the source.
* On later steps inspect the eastern neighbor first, then the current
  raw bit. The two toggles correspond to these two positions.
* At the first low, carry the old value of its toggle west and invert
  only that toggle. Once carrying a value, ignore subsequent raw bits.

The [synchronous update](../../../Rule30/TrackToggleJoint.lean) reads the
current raw row while computing the next auxiliary row. That puts the
auxiliary messages one tick later than the corresponding readings.
The [projection theorem](../../../Rule30/TrackToggleDevice.lean) holds on
arbitrary binary rows. The sender behavior below uses the stated
nonempty input family.

## Why a single toggle works

For positive scan age a, let F be the largest power of two dividing a.
The first low is always at the same moving offset for that F. Distinct
F have distinct offsets. The successive ages hitting one offset are
F, 3F, 5F, 7F, … . Therefore at age F(2m+1) the old toggle value
is m modulo two. This [parity proof](../../../Rule30/TrackToggleVisit.lean)
gives exactly the bit Stack needs.

[Lane](../../../Rule30/TrackToggleLane.lean) and
[Step](../../../Rule30/TrackToggleStep.lean) track each scan and both toggles
through the actual local update. [Port](../../../Rule30/TrackTogglePort.lean)
proves delivery of the corresponding bit at every generation 2a+1
for a positive, with no intervening packets.
[Boot](../../../Rule30/TrackToggleBoot.lean) proves that exactly the packet
of age L+1 is accompanied by the boot pulse. As before, the input
selects a starting time on a common paperfolding sequence.

At each interruption there is also a genuine raw bit at or west of
the scan site on the [next deeper ray](../../../Rule30/TrackToggleRay.lean).
It differs from the first visit exactly when the outgoing toggle
is high. At the next visit 2F ticks and 2F sites east it reverses.
Changing that raw bit alone reverses the later raw reading as well.
This is a separate causal test. The sender has no access to the
variable distance of that deeper ray and does not use it.

## Exact scope and replay

[Receiver](../../../Rule30/TrackToggleReceiver.lean) proves the external reply
is exactly one tick later than Stack's. For every nonempty queue and
every cyclic table the external report occurs iff the queue halts.
For every program and configuration of the two-counter machine
encoded by the fixed interpreter, the [result](../../../Rule30/TrackToggleResult.lean)
gives a unique report time on halting inputs and silence on nonhalting
ones. The full sender transition is verified in Lean. The receiver
proof is at the event level. The executable is checked independently.

```sh
make orbit_fast
python -m research track_toggle
python -m unittest discover -s tests -p 'test_track_toggle.py'
lake build Rule30.TrackToggleResult
```

The runner packs the entire sender and raw row into bit planes,
advancing every site on each tick. The selected orbit backend
independently checks four raw sites around the outlet on every
generation. Tests include a separate cell-by-cell update and compare
generated reads to the scalar Stack replay. For cyclic rules `0` and
`10` the results through generation 66,001 are as follows.

| Tape | Raw low at zero | Boot | First generated bit at generation, site | Auxiliary reply at zero |
| --- | --- | --- | --- | --- |
| 01 | 54 | 107 | 1 at 4995, −54 | 65599 |
| 11 | 56 | 111 | 0 at 39555, −56 | None through 66001 |
