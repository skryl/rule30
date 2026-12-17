# A stationary alarm that can start after the marker has gone by

The original [Crossbar](../../track_chime/crossbar/README.md) and
[Crank](../../track_chime/crank/README.md) rows already support repeated reports.
At any start tick t, compare these two pairs in order.

| Tick | Left sample | Right sample |
| --- | --- | --- |
| t | −2 | −1 |
| t + 11 | −1 | 0 |

Report at t + 11 if either bit differs. Run the comparison every tick.
A listener can begin at any time, with no phase, threshold, reference
tape or knowledge of the initial row. It uses three fixed sites and
two dates. No extra initialization cells are needed.

* Crossbar reports after **every** cutoff exactly for input 11.
* Crank reports after **every** cutoff exactly for the low pin.
* On the other inputs neither comparison ever fails. Overwriting the
  generated direction cell controls the entire subsequent answer, even
  if that reverses the decision.

[Gate and Turn](../../../Rule30/DoubleRelayBobbinTrackPostSwingGate.lean)
prove both equivalences with the triple of raw command observations
at indices i, i + 10 and i + 20 for some i. These two families predict
their eventual outcomes early. Recurrence alone does not make their
gates sensitive to a later, initially unknown halting time.

## Why a late listener succeeds

The 137-cell wall moves 25 sites per tick. In 11 ticks it shifts by
275, congruent to 1. Thus the comparison is phase independent.
[Silence](../../../Rule30/DoubleRelayBobbinTrackPostSwingWatch.lean) follows
from the light cone before the decision and the protected wall to the
west of an eastbound marker forever after it.

For a westbound marker at j, an [exact cone check](../../../Rule30/DoubleRelayBobbinTrackPostSwing.lean)
proves that cell j − 4 at tick 11 differs from cell j − 5 at tick 0.
The check covers every possible eastern continuation. If both comparisons
at a station ending at i held for ticks 0 through n, Rule 30's left
permutivity would force the same agreement n sites farther west at
the initial tick. This is [adjacent trace recovery](../../../Rule30/Center.lean).
Taking n = i + 3 − j when nonnegative contradicts the cone check.

The marker advances 19 sites west every 65 ticks. After k such steps,
when j − 19k ≤ i + 3, at least one comparison starting between
65k and 65k + i + 3 − j + 19k must fail. This holds even if the marker
is already far to the west of the listener. It guarantees unboundedly
many reports, without claiming a constant bound on the gaps.

## Replay

Run `python3 -m research double_relay_bobbin_track_post_swing` and repeat with
`--start 4096` to arm the detector long after the first passage.
For Crossbar m = r = 0, the ordinary 11 input first reports at tick
554. Starting at 4096 gives a fresh report at 4107. Forcing the
single site 164 low at tick 11 suppresses both. The replay also
tests the opposite intervention on all three low inputs.
