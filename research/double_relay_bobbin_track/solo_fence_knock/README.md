# A one-site announcement for every generated reply

Watch **site 11** at every tick. If the last four samples are `1100`
or the last five are `01000`, read the **next** sample. A zero answers
yes and a one answers no. Keep sliding by one tick, including across
the answer. There is no reset rule or exclusion interval.

On the [Pulse](../../penta/tempo/README.md) compilation of any two-counter machine
and starting state this announces infinitely many visits, even if every
answer is no. From **any** cold start a yes will occur exactly when
the machine terminates. After termination all sufficiently late answers
are yes. The [proof](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockPulse.lean)
uses the literal eastern payload, one unedited Rule 30 row and an
infinite, job-specific western preparation. It does **not** establish
universality on a fixed periodic background.

## Why an announcement cannot slip a tick

Use the retuned pilot of [Pair](../solo_fence_pair/README.md).
Let R be the receipt tick. Change one target among the alternating
station highs. Require a low at R−2 and recompute the remaining guards
and polarity. The last five samples before the answer have this form.

| Tick relative to R | −5 | −4 | −3 | −2 | −1 | 0 | +1 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Site 11 | A | 1 | C | 0 | 0 | complement of launch | 1 |
| Site known low on the guard | 15 | 14 | 13 | 12 | 11 | | |

The [local Rule 30 calculation](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockWedge.lean)
gives C = 1 or A = 0. Thus if C is low, the window is `01000`,
and the pair ending at −2 cannot already announce an answer. If C is
high, the suffix is `1100`. Even a low answer cannot give another
announcement, because the shifted prefix would be `1C000`. There
are no earlier consecutive lows and the next stage starts high.
[Classification](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockHear.lean)
and [assembly](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockRow.lean)
prove this for every ordinary tick across all joins. After a visit at V
the next visit is at tick 2^(3(V+101)) + 837(V+1) + 75000 or later.

## What carries the decision

[Source](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockSource.lean)
identifies each decoded bit with a symbol appended by a previous
physical high at an earlier command on this row. Replacing only the
launch cell by b preserves every earlier station sample, including
the announcement, and produces the complement of b at receipt.
Later stages on the altered trajectory are outside this guarantee.

[Hardware](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockPast.lean)
reconstructs the 2k control cells for a k-hop flight from its geometry
and two adjacent moving histories strictly before launch. The compiler
still uses moving-reader appointments. Neither the geometry nor those
histories are assumed to conceal information about the queue.

## Reproduce

Run `python -m research double_relay_bobbin_track_solo_fence_knock`. The short
examples use earlier whole-clock copies of two actual rank-two commands
with appendants `1` and `01`, as in Pair. They exercise both announcements.

| Input | Remaining queue | Receipt | Last five and answer | After flipping the launch |
| --- | --- | --- | --- | --- |
| 1 | 01 | 7159 | 010001 | 010000 |
| 10 | 1 | 1271 | 111000 | 111001 |

[Tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_solo_fence_knock.py)
also restart the decoder at every possible tick of three five-flight
runs, and perturb each launch separately. The finite runs check
the wire and receiver. The infinite construction is proved in Lean.
