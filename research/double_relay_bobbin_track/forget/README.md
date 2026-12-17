# Forgetting old stationary samples

The arbitrary-start [two-site locator](../locator/README.md)
can eventually discard every early observation. It decides the current
ordinary report from the most recent **half of the history plus a
logarithmic margin**, with no separate copy of a startup record.

Suppose recording begins at ordinary tick s on an unmodified Queue
board prepared from the moving-frame master at age T. These quantities
are unknown to the receiver. It records sites 0 and 1 as the pair
`(center, center OR east)`. Let B be the number of intervals recorded,
so there are B+1 pairs. Let Y = 2T+s.

The receiver applies the western inverse and searches the possible
advances in increasing order, keeping the first match. The old
uniqueness requirement could force a wait depending exponentially on
s. Here only competing advances b smaller than T matter. At the same
western extent the competing master ages differ by T−b. Their first
disagreement from the western edge lies no farther than
4^(T−b) ≤ 4^T at every age, by
[Clock.Root.no_return](../../../Rule30/Clock.lean).

For any d, drop the first d pairs completely. Sufficient inequalities for
recovering both T and the retained segment's initial elapsed time s+d
are

```
Y + 2d ≤ B
2·4^T ≤ Y + B.
```

The first inequality exposes the western edge. The second puts the
disagreement inside a reconstructed prefix at some time during the
recording. This second condition depends on the end alone.

* On a fresh late start with Y ≥ 4^T, B = Y suffices.
* Even a new recording over ticks s+d through s+3d alone suffices if
  d ≥ max(Y,4^T).
* With d = floor((B−floor(log₂ B))/2), the two inequalities hold
  whenever B ≥ 2^(Y+1). No more than (B + floor(log₂ B) + 3)/2
  pairs need to be retained. No estimate of s or T enters this rule.

For the fixed eight-rule Script interpreter this last choice eventually
gives the right answer on every tick. Unboundedly many reports occur
exactly when the simulated program stops. As in the original late
listener, early decisions are provisional. The least-match rule can
also give provisional answers when a conservative receiver abstains.
The stationary record, the hypothesis search and the external cyclic
tag computation still take unbounded resources.

## Verification

```sh
lake build Rule30.DoubleRelayBobbinTrackForget
python3 -m research double_relay_bobbin_track_forget
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_forget.py -v
```

The small master 101 advanced three times and recorded from ordinary
tick four gives 2,049 pairs. Only the final 1,031 are kept. Those pairs
give the correct advance three and the retained start 1,022.
The replay tests this geometric recovery, independent of tag execution.

* [Least](../../../Rule30/DoubleRelayBobbinTrackForgetLeast.lean) proves
  `first`, `measured` and `immediate` for arbitrary rooted seeds.
* [Crop](../../../Rule30/DoubleRelayBobbinTrackForgetCrop.lean) proves `crop`
  and `now` for any admissible discarded part.
* [Forget](../../../Rule30/DoubleRelayBobbinTrackForget.lean) proves `retained`,
  `third`, `current` and `Fixed.machine` in
  `Rule30.DoubleRelay.Bobbin.Track.Forget`.
