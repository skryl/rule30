# Three possible outcomes for a Flare front

[Resolution](Rule30/TrackFrontCases.lean) ·
[Shield](Rule30/TrackFrontSeal.lean) ·
[Finite graph](track_front_cases.py)

At the first disagreement with the western Flare background, consider
three kinds of contact. Local words below are in increasing site order.

| Contact | Consequence |
| --- | --- |
| [Committed](TRACK_FRONT_ALARM.md) weight at least 16 | The stationary alarm will report or has already reported. |
| Phase 124 and `0001` or `000000` | The [shield](FLARE_BEAM.md) keeps the alarm silent forever. |
| Phase 2 and `0101`, `0110` or `0111` | The [Lookout](FLARE_LOOKOUT.md) gate decides. After one startup test, its fourth cell at eleven-tick intervals is the only input to the release decision. |

## Checked in Lean

Start with a first disagreement at least 14 cells east of a fixed
station. Compare each sample to the one eleven ticks earlier. If any
of the three contacts occurs later, the table applies to that original
station **including its whole history from startup**.
`TrackFront.persist` proves commitment survives shifting the observation
origin forward by any number of ticks. `TrackFront.gateAlarm` gives
the exact [Wicket](COUPLER_WICKET.md) alternative. No reset or
intervention is used.

## Finite check of the approach to these contacts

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

This finite calculation suggests a contact within 100 ticks unless
a+r increases. The Lean proof transferring this graph to arbitrary
orbits is in progress. A bound on the total eastward advance is also
needed to guarantee a contact. Neither the classification nor the
alarm supplies a link from arbitrary cyclic tag halting.

```sh
lake build Rule30.TrackFrontCases
python3 track_front_cases.py
python3 -m unittest discover -s tests -p test_track_front_cases.py
```
