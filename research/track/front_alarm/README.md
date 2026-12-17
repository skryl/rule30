# Three consecutive ticks detect commitment

[Exact alarm](../../../Rule30/TrackFrontAlarm.lean) ·
[First arrival](../../../Rule30/TrackFrontArrival.lean) ·
[Regeneration](../../../Rule30/TrackFrontRegenerate.lean) ·
[Local certificate](../../../Rule30/TrackFrontRank.lean)

Choose one physical site and watch for **010** in its vertical trace.
The check runs continuously from the initial row. It uses neither an
external clock nor a calculated launch date.

Use the [Flare front](../front/README.md) convention. At time zero all sites
west of a agree with Flare at phase q + position and site a disagrees.
The rest of the initial row is unrestricted. Choose i ≤ a−29 with
q + i ≡ 1 (mod 13). Then the following are equivalent.

1. The three consecutive samples at i are 010 at least once.
2. At some time the first disagreement with the evolving Flare
   background enters any of the 599 committed four-cell states.

This is a stationary recognition theorem. The event recognized is
entry into a physical class. We still need a simulation that produces
this event exactly on queue exhaustion for arbitrary programs.

## What determines the first pulse

Suppose the first disagreement at tick T is at b, at least 15 cells
east of i, and its committed weight is r. With an initial margin of
at least 14 cells and the phase condition above, the **first** 010
at i ends on tick

    T + 2(b − i) + 30 − r.

At that instant the row has the [FuseLine](../../../Rule30/QueueVetoFuseLinePath.lean)
relay form at i. The pulse can travel on by another 13 sites every
26 ticks, immune to all eastern data. This timing law is a prediction
about the orbit. The station never uses it to choose when to look.

## Proof

* A six-bit rank decreases strictly until the front reaches phase 66,
  where the discrepancy is a live relay. This takes at most 39 ticks.
  On every step before regeneration the weight increases by exactly
  1 + twice the signed displacement. Initial rank plus weight is at
  most 58 and the terminal weight is 30. Hence the net westward
  displacement to regeneration is at most 14 cells.
* The [history bound](../../../Rule30/QueueVetoFuseTrackHistoryBound.lean)
  excludes earlier pulses up to the relay handoff, including samples
  that straddle it. The downstream relay theorem supplies the first
  pulse. Summing the weight equalities gives the time above.
* The first commitment can occur at most 14 cells west of the initial
  front, even after an unbounded wait. A starting margin of 29 thus
  suffices. Without commitment the station sees only its periodic
  background, which excludes 010 in this residue class.

Run `lake build Rule30.TrackFrontAlarm` for the proof.
`python3 -m research track_front_alarm` regenerates the rank table.
`python3 -m unittest discover -s tests -p test_track_front_alarm.py`
also replays one finite patch for every committed state, inspecting
all earlier samples as well as the predicted arrival.
