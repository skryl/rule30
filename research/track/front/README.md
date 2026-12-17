# A stationary receiver for 599 local Flare states

[Three-tick receiver](../front_alarm/README.md) ·
[Receiver](../../../Rule30/TrackFrontReceiver.lean) ·
[Travel time](../../../Rule30/TrackFrontCrossing.lean) ·
[Path proof](../../../Rule30/TrackFrontPath.lean) ·
[Finite certificate](../../../Rule30/TrackFront.lean)

A fixed site checks for a disagreement with its reading eleven
ordinary ticks earlier. This simple alarm recognizes a class of
**moving disturbances at unknown times and distances**. No external
observer tracks the disturbance during execution.

Start with the [Flare](../../compass_queue/flare/README.md) background west of
the first site a that disagrees with it. Put the receiver at i ≤ a−14.
Everything to the east may be arbitrary. The exact equivalence is

* the site i breaks its eleven-tick rhythm at least once,
* if and only if the first disagreement enters one of **599 committed
  states** at some time, including possibly tick zero.

Once one of these states occurs, every site d places to its west
is crossed by the first disagreement between 2d−6 and 2d+15 ticks
later. Any continuation beyond the four cells defining that state
is allowed. A first crossing at the receiver forces a departure
from the background there.

## What the state records

At tick t let a(t) be the first disagreement with the continued
background. The four cells begin at a(t). Its first bit must be
the complement of the expected bit. Record the Flare phase
p = q + 39t + a(t) modulo 143 and the next three actual bits u,v,w,
where q is the initial phase at zero.

There are 143·8 = 1,144 states. The [table](track_front.py)
indexes them by 8p + u + 2v + 4w. Its generator reuses the
[history graph](../../queue_veto/fuse_history/README.md). The Lean proof follows
the same four-cell transition calculation with a stronger certificate.

For a transition with displacement Δ and successive weights r,s
there are two bounds.

* **Waiting.** The 545 other states have weights from 0 to 13.
  When the target is waiting, the source also was waiting and
  r ≤ s + Δ. Until commitment the front therefore never retreats
  more than 13 sites from its initial position.
* **Committed.** The 599 states have weights from 16 to 31. Every
  successor is committed and 2Δ+1 ≤ s−r. Summing for t steps
  gives 2(a(t)−a(0))+t ≤ 15. Combined with the existing
  [maximum speed](../../../Rule30/QueueVetoFuseTrackBoundarySpeed.lean)
  this pins the travel time down to the interval above.

The front can advance by many cells eastward in one step but
can move west by at most one. It cannot skip the receiver on
the way west. Before its first arrival the receiver has only seen
the periodic background, including at least eleven initial samples.
The first departure must therefore break the local rhythm.

## Remaining problem

The front must be the **first** disagreement. A matching four-bit
word elsewhere is insufficient. The theorem supplies an exact
physical target for a sender. It does not show that an arbitrary
compiled cyclic tag computation drives the front into the committed
class exactly on halts. The [failed deep contact](../../queue_veto/fuse_reverse/README.md)
is not assumed.

```sh
lake build Rule30.TrackFrontReceiver
python3 -m research track_front
python3 -m unittest discover -s tests -p test_track_front.py
```

The finite tests regenerate all weights and replay one finite patch
per committed state, checking the stationary alarm on every tick
through the bound. Lean checks the local inequalities and proves
the result for all distances and all eastern continuations.
