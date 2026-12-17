# An intact Flare half protects the intervening history

A fixed receiver can listen from startup, even when the contact date is
unknown. The [history theorem](../../../Rule30/QueueVetoFuseTrackHistoryBound.lean)
holds for **any** Rule 30 row with a western Flare background.

Suppose the medium is intact strictly west of a at tick zero and strictly
west of b at tick T. At every intervening tick it is intact strictly
west of

    min(a − 13, b − 3).

Both margins are independent of T and of all eastern data. In
particular, if the initial exterior reaches site 13 and a later one
reaches site 3, site zero has followed the background at every tick.
Any departure there prevents that degree of recovery forever.

## How the proof works

At the first site where a row differs from Flare, keep its phase and
the three bits immediately east. The bit at the disagreement itself is
forced. These 143 × 8 states have two kinds of bounds.

* In 457 states, the front has retreated by at most a specified number
  from 0 through 13 since any earlier time.
* In 687 states, the front can advance by at most a specified number
  from 0 through 3 in the entire future. Every successor remains in
  this second group.

The [certificate](../../../Rule30/QueueVetoFuseTrackHistory.lean) checks all
one-step inequalities in the Lean kernel. The [local calculation](../../../Rule30/QueueVetoFuseTrackHistoryEdge.lean)
determines the next four bits from the available data. The
[transition proof](../../../Rule30/QueueVetoFuseTrackHistoryStep.lean) allows
every eastern continuation consistent with these bits, including a
first disagreement far outside the window.
[Iteration](../../../Rule30/QueueVetoFuseTrackHistoryPath.lean) controls arbitrary
elapsed times. The [Python generator](queue_veto_fuse_history.py)
and [tests](../../../tests/python/queue_veto/test_queue_veto_fuse_history.py) regenerate the
certificate independently of the proof.

## Consequence for compiled Track

Start with Flare phase 1 at site zero and the same medium through site
13. If a [phase-compatible contact](../fuse_phase/README.md) occurs at
site s = 6 + 13m with m positive, a high gives the **first** temporal
010 at site zero 17 + 26m ticks after contact. A low makes that
three-tick pattern absent forever. The [station](../../../Rule30/QueueVetoFuseTrackHistorySignal.lean)
can observe every tick from startup without knowing the date, rank,
phase or contact position.

**Correction.** The [compiled Track corollary](../../../Rule30/QueueVetoFuseTrackHistoryResult.lean)
assumes the full deep-contact predicate, which
[reverse evolution](../fuse_reverse/README.md) proves impossible.
The general history theorem and the [stationary receiver](../../../Rule30/QueueVetoFuseTrackHistorySignal.lean)
do not assume this predicate.
