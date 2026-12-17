# Twenty contacts on any eastbound light ray

Let the observation site at tick t be r + t for a fixed integer r.
Count a contact when the row strictly to its west is a Flare half and
the site itself is the **first disagreement** with that medium.

[There are at most 20 such contacts](../../../Rule30/QueueVetoFuseTrackVelocityOrder.lean)
on the whole orbit. This holds for every Rule 30 row, even one with
arbitrary infinite exteriors. It places no restrictions on when the
contacts occur, what phase they use, or how much preparation went into
the initial row.

This limits repeated approaches to the same moving tap by the edge of
a western Flare half. It says nothing about an ordinary bit change
without that half, successive taps on widely separated rays, or the
stationary [Wicket](../../coupler/wicket/README.md).

## A whole band

For the moving interval from r + t through r + t + w, all contacts
fall in [at most two windows](../../../Rule30/QueueVetoFuseTrackVelocityBand.lean).
The first contains at most `1 + floor((3455 + 3w)/23)` consecutive
ticks, the second at most `165 + w`. The gap can be left unspecified.

Consider three ordered contacts. If the first and second are too far
apart for [fast motion](../fuse_velocity/README.md), the middle
contact must be slow. The front can then gain at most 164 sites by
the third contact. This gives the two windows without needing an
initial clock or a right-hand periodic tail.

## Counting exact returns

Use the signed displacement from the ray, positive eastward in the
fast class and westward in the slow class. Inside either class the
[contact masks](../../../Rule30/QueueVetoFuseTrackVelocityVisits.lean) track
all displacements still capable of a return. Each bit represents a
displacement and a visit count. Once a path moves beyond the certified
return distance, it can never revisit zero in that class.

Lean checks all four predecessor links for every one of the 6,829
variable-width prefixes. [Each update](../../../Rule30/QueueVetoFuseTrackVelocityPass.lean)
shifts the displacement and increments the count when it reaches zero.
The [counter](../../../Rule30/QueueVetoFuseTrackVelocityStep.lean) permits at
most twelve fast visits followed by at most eight slow visits.
[Induction on physical time](../../../Rule30/QueueVetoFuseTrackVelocityCount.lean)
then bounds every finite segment starting at tick zero.

[Independent calculation](queue_veto_fuse_visits.py) reconstructs
the masks from the displacement graph. A [finite replay](../../../tests/python/queue_veto/test_queue_veto_fuse_visits.py)
on a single orbit reaches eight contacts at ticks
0, 2, 14, 21, 23, 25, 27 and 28. The upper bound of twenty is not
claimed to be attained.
