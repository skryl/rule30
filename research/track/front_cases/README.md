# Three possible outcomes for a Flare front

[Classification](../../../Rule30/TrackFrontDecisionResult.lean) ·
[Progress bound](../../../Rule30/TrackFrontDecisionBudget.lean) ·
[Resolution](../../../Rule30/TrackFrontCases.lean) ·
[Finite graph](track_front_cases.py)

**The only remaining unbounded wait for this alarm is a Lookout latch.**
Start with Flare on the west, a finite patch, and any spatially periodic
tail on the east. Suppose the first site differing from Flare is a.
Place a fixed detector at any i ≤ a−14 and compare each sample starting
at tick 11 with its value eleven ticks earlier. This comparison runs
without any timing or phase selection.

There is a computable bound by which the row reaches at least one of
three contacts. At each contact read local words in increasing site order.

| Contact | Consequence for the original alarm |
| --- | --- |
| [Committed](../front_alarm/README.md) weight at least 16 | The station will report or has already reported. |
| Phase 124 and `0001` or `000000` | The [shield](../../flare/beam/README.md) keeps it silent forever. |
| Phase 2 and `0101`, `0110` or `0111` | The [Lookout](../../flare/lookout/README.md) gate decides. After one startup test only the fourth cell sampled every eleven ticks can release it. |

The gate can subsequently commit. The theorem bounds the time needed
to reach this choice, leaving the wait for a low unrestricted. It
does not establish that any infinite wait occurs or that an arbitrary
cyclic tag program chooses the release. The perfect Flare row lacks a
first disagreement and is already periodic.

## Bound and meaning

For a spatially periodic eastern tail of period P beginning at site d,
set M = d + P + 142. For a moving Queue clock one can instead take
M = d + 2P + 143 with d the header site and P the clock period. Put

    S = floor(max(0, 3(M − a) + 3455) / 23).

By S + 17,801 one of the three contacts has occurred. By S + 17,812
there is either a commitment, a permanent shield, or a **ready** latch
at some site b and tick T. In the last case the exact equivalence is

    the original station reports at some tick
      iff site b+3 is low on at least one tick T+11k, k ≥ 0.

The classification is a proof about the fixed detector. The detector
itself never measures b, knows T or changes the row. For a matched
station with the larger starting margin, [three consecutive samples](../front_alarm/README.md)
recognize the same commitment.

## Proof in Lean

After tick S, the [eastern advance bound](../../queue_veto/fuse_velocity/README.md)
allows at most another 164 cells of advance from the current position,
for all possible continuations. The argument compares the position
at S + 1 with the one 17,800 ticks later.

Until the first contact, let b denote the first disagreement and r its
weight. Then b + r never decreases and 0 ≤ r ≤ 13.
[Prefix trees](../../../Rule30/TrackFrontDecision.lean) determine a secondary
rank k in 0 through 99. At each tick where b + r is unchanged, k
strictly decreases. Thus

    100(b + r) − k

increases by at least one per ordinary tick. Its total increase is
at most 100(164 + 13) + 99 = 17,799 without a contact.

[Persist](../../../Rule30/TrackFrontCases.lean) proves that shifting the row
forward by any number of ticks preserves eventual commitment. Hence
the contact resolves the detector's entire history from tick zero.
A gate test that succeeds commits one tick later. A miss brings the
latch to the [ready state](../../coupler/wicket/README.md) in eleven ticks.

## Reproducing the certificate

For a waiting state at position a of weight r, the quantity a+r
cannot decrease before commitment. The generator examines transitions
where this quantity stays constant. Starting with all 1,144 four-cell
states, split a prefix into its two possible extensions when the
unknown continuation leaves a cycle in this graph.

The resulting 2,325 prefixes have length at most 17. Stop at any
of the contacts in the table. All 5,295 remaining equal-weighted-position
edges strictly decrease a nonnegative rank bounded by 99. The tests
check the prefix partition and recompute each allowed pair by
overlapping the predicted output word with the next prefix. They
include every possible length of a jump that can preserve a+r.

The [kernel check](../../../Rule30/TrackFrontDecisionCheck.lean) verifies
the packed trees and the [rank theorem](../../../Rule30/TrackFrontDecisionRank.lean)
connects the check to all continuations under Rule 30. The Python
generator is unnecessary to verify the Lean proof.

```sh
lake build Rule30.TrackFrontDecisionResult
python3 -m research track_front_cases
python3 -m unittest discover -s tests -p test_track_front_cases.py
```
