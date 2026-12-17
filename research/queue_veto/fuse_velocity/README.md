# An eastern limit for every moving clock with a Flare exterior

An intact western Flare half cannot follow the moving queue at an
arbitrarily late time on one fixed input. This now holds for **every
phase, every cadence and every fixed or sublinear gap** to a fixed
moving ray. It needs neither a calibrated voltage nor a particular
receiver.

[The theorem](../../../Rule30/QueueVetoFuseTrackVelocityResult.lean) applies to
any [moving clock](../../../Rule30/CompassQueueFast.lean). Let A be the first
initial disagreement with the western Flare background. At tick t let
a(t) be the first disagreement with that background evolved for t ticks.
For header site d and header period P define

    L = d + 2P + 143
    S = floor(max(0, 3(L − A) + 3455) / 23).

* At every tick, a(t) ≤ L + S + 165.
* At any t > S and any u ≥ 0, a(t + u) ≤ a(t) + 164.

Both bounds are in stationary coordinates. If a receiver needs this
half extending to within g cells of site r + t, it requires
`g ≥ r + t − L − S − 165`. In particular g must grow linearly for a
sequence of such contacts at a fixed r. For moving tap ranks use their
individual coordinates in place of r.

This still permits a signal travelling west through a growing region,
a stationary receiver, or a different background. A finite initial
patch can affect S. The bound by itself concerns a single fixed clock.

## Why the front cannot follow the clock

[A finite prefix cover](../../../Rule30/QueueVetoFuseTrackVelocityFit.lean)
classifies the physical state at a(t) using the phase and at most 53
cells starting at that site. The 6,829 prefixes have two possible
roles, each with an integer weight.

* If the later prefix is fast, the earlier one is fast and
  `26 + earlier weight ≤ 3 displacement + later weight`.
  The weights range from 0 to 3455.
* If the earlier prefix is slow, the later one is slow and
  `earlier weight + displacement ≤ later weight`.
  The weights range from 0 to 164.

Here displacement is the signed advance during one ordinary tick.
[Adding the inequalities](../../../Rule30/QueueVetoFuseTrackVelocityWalk.lean)
shows a fast prefix at time t would imply
`26t ≤ 3(a(t) − A) + 3455`. A slow prefix bounds every later advance
from it by 164, independently of the eastern data.

The clock independently forces `a(t) ≤ L + t`. Compare any changed
tap for the first period with an unchanged header site congruent to
it modulo 143. If the Flare half reached too far, both sites would
have identical values now and after the next period. One must change
and the other cannot. Combining these estimates excludes fast
prefixes after S.

## Arbitrary periodic eastern tails

[The extension](../../../Rule30/QueueVetoFuseTrackVelocityPatch.lean) needs
no queue. Suppose a row is spatially periodic with period P from site
d eastward. There is a fixed upper bound on the extent of every
western Flare half at every tick, **if and only if the initial row
is not itself Flare everywhere**. Even a Flare half appearing only
later implies that a western half already existed at tick zero.

For a known initial Flare half ending strictly before site A, take
L = d + P + 142 in the formulas above. The ceiling remains valid
even if the actual first disagreement is later than A. The
[periodic tail proof](../../../Rule30/QueueVetoFuseTrackVelocityTail.lean)
propagates spatial periodicity at speed one. A first disagreement
too far inside that tail would have to equal the preceding period's
bit. The same comparison 143-aligned within the intact half forces
those two Flare phases to agree, contradicting the disagreement.

Every moving clock already excludes the perfect row. The clock
ceiling with its original L likewise requires only a known initial
Flare half, without locating the first disagreement.

## Verification

The [table](../../../Rule30/QueueVetoFuseTrackVelocityBook.lean) contains four
inverse links per prefix. The [backward proof](../../../Rule30/QueueVetoFuseTrackVelocityBack.lean)
selects the actual pair of eastern input bits. The ordinary forward
rule and those two bits uniquely force the remaining input. Lean
checks all 27,316 links, including the displacement inequalities and
the exact prefix cover, then proves the bounds for unbounded times.

[Independent replay](queue_veto_fuse_velocity.py) uses just the widths
and classes from the table to rebuild every literal prefix, predecessor
link, residual word and weight. [Tests](../../../tests/python/queue_veto/test_queue_veto_fuse_velocity.py)
compare the full regenerated table and check trajectories against a
separate Rule 30 simulator.
