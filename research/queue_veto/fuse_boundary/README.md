# How far can a blank guard follow the queue?

The [single-contact receiver](../fuse_track/README.md) needs eleven
zeros immediately east of a raw voltage tap, plus the Flare background
to its west. **Even six zeros suffice to force a finite bound on the
command rank** for a fixed encoded input. Waiting for an arbitrarily
late echo of that command does not remove the bound.

Write P for the clock stride in ordinary ticks, E for its initial age,
and D for the header coordinate minus the start of the finite patch.
On a genuine command of rank j, probe after
`2^j + k·2^(j+2)` strobes for any k ≥ 0. If this receiver is ready at
the raw tap, then

    j ≤ D + 31 P E + 4.

Allowing δ extra ordinary ticks along the moving tap with 2δ ≤ j
relaxes the bound to

    j ≤ max(D + 31 P E + 4, 4D + 28).

The [conditional halting theorem](../../../Rule30/QueueVetoFuseTrackBoundaryResult.lean)
uses the compiled Track hypotheses. If every halting run delivered its
ten-cell warning at least once through this precise interface, testing
for exhaustion at the nonnegative part of that second bound plus 30
commands would decide halting. The result leaves other eastern guards,
backgrounds and timing conventions open.

## Why a late echo has the same problem

At the probe, adding E strobes returns every cell strictly east of
the tap to its initial value in the moving frame. The total age is a
multiple of `2^(j+1)`. [Reversing the known half](../../../Rule30/QueueVetoFuseTrackBoundary.lean)
then recovers a stretch of the original western medium immediately
east of every sufficiently deep tap. Flare has no six consecutive zeros.
The [periodic exterior](../../../Rule30/QueueVetoFuseTrackBoundaryCode.lean)
fixes the initial extent of this medium even when its presence is known
only from the future contact.

If δ exceeds P E, the return has already happened. A
[143-phase potential](../../../Rule30/QueueVetoFuseTrackBoundarySpeed.lean)
shows that an intact Flare half can retreat by at most (t+6)/2 cells
during t ordinary ticks, whatever lies to its east. Applying this to
the [extra elapsed time](../../../Rule30/QueueVetoFuseTrackBoundarySlide.lean)
yields the second bound. The [independent test](../../../tests/python/queue_veto/test_queue_veto_fuse_boundary.py)
regenerates the potential and checks all one-step inequalities. Lean
checks them again in the kernel and proves the bounds for all times.
