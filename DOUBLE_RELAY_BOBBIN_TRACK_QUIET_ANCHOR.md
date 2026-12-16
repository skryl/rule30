# A single raw report at every X opening

The [Quiet clock](DOUBLE_RELAY_BOBBIN_TRACK_QUIET.md) can report the
exhaustion of **every Weave table** on one raw Rule 30 bit per pair of
generations. A low means the next X word is present. A high means it has
vanished. All later reports are then high on the same right-moving ray.
The correspondence uses neither a special final word nor a minimum
payload length.

This is an external generation observer. It still reads one raw
command bit per processed tag digit. Its absolute tail counter supplies
the next generation boundary, so the observer also has access to the
span length. The report does not choose the boundaries. The ray is
stationary in the moving frame only.

## Schedule

Start on the finite patch `Quiet.board (Weave.input w)` with blank
exteriors. The leftmost occupied coordinate gives the initial extent.
At command number `k`, let `s` be the current Quiet elapsed time and
`r` the visit slot, starting at zero and increasing by at least one
per pair of generations. Extra slots model missed report opportunities.
All readings below are on the same unmodified orbit.

* Compute `δ = 1` if the reference pair has a high on ray `tap(k+2)`
  at age `2^(k+1)`, and `δ = 3` otherwise.
* Read the report at `t = s + (δ + 8r) 2^k`, `x = t + tap(k+2)`.
* Save the current absolute tail index. Process commands up to that
  index, taking each at `t = s + (5 + 8r) 2^k`, `x = t + tap(k+1)`
  and updating the usual Quiet counters. Take the new tail index and
  repeat for a second span. Then advance the slot.

The two spans consume first an X generation, then its written Y
generation. The end indices depend on the real earlier command bits.
With no work in a span, its start and end coincide. This same rule
gives strictly increasing report dates after exhaustion without a
separate halt branch.

The low byte of a nonempty X word is 1 or 2. Empty has value zero.
The rank-`k+2` ray alternates under a shift of `2^(k+2)` ticks,
so the calibration places zero on a high and both other cases on
lows. At an empty opening with index `K`, each further slot takes
exactly `2^(K+3)` ticks and moves the contact the same distance east.
Any unbounded subset of visits suffices to observe the first or a later
high. There is no stationary-site or autonomous steering claim.

## Causal checks

A missed appointment and a reversed raw cell have different effects.
Skipping any finite number of slots preserves every command. Reversing
the actual report cell at a live X opening preserves the first command
and **inverts the second command** at its unchanged date. For a Track
table the altered append/no-append choice changes the absolute tail
index. The altered run need not be a second valid encoded launch.
After exhaustion, reversing the report cell instead cancels all future
repeats on that ray. No further command is scheduled there.

The Lean modules `Rule30.DoubleRelayBobbinTrackQuietAnchor*` prove the
boundary recurrence, calibrated signal, strict chronological order,
online receiver, lock and intervention. In namespace
`Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor`, the principal endpoints
are `heard`, `stationary`, `recurring`, `reports`, `script`,
`dispatch` and `cancel`. The fixed Script table works for every finite
two-counter program and initial configuration.

## Literal replay

```sh
python3 double_relay_bobbin_track_quiet_anchor.py
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor.py'
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorEdit
```

The Python replay evolves every tick on the closed 128-ray band,
with a small calibration limit of rank 20. The example table emits an
eight-digit Y0 for X0 and four zeros for X1. It consumes that written
word before the second report.

| Input | Commands to first high | First high (t,x) | Period |
| --- | ---: | ---: | ---: |
| X0 | 16 | (786427, 786378) | 524288 |
| X1 | 12 | (57337, 57299) | 32768 |

The tests also route the generated Y0 back to a live X1. A separate
Track trial reverses the cell at `(1,−4)` of an X0 launch. The first
command remains high at `(5,1)`, while the command at `(2059,2054)`
changes from low to high and appends twelve more digits.
