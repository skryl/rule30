# A stationary receiver for a selected X opening

Fix any Weave table, input and visit number `j`. A finite preparation
on the existing [Watch Ray rail](../../compass_queue/station/README.md) has its first
`01` at sites 0 and 1 exactly when the X word at visit `j` is empty.
If the X word is still present the detector stays silent forever.
The full [Anchor receiver](../quiet_anchor/README.md)
still works on this modified orbit through that visit, including every
command in both spans before it.

The visit is selected in advance. Preparation computes its location
using the earlier command history. The resulting fixed-site detector
requires no external clock. This is a family of finite preparations,
one per selected visit. Existence of a member that fires is equivalent
to halting for the fixed Script interpreter. One preparation does not
monitor all future visits.

## Physical connection

Write `K` for the absolute command index at the chosen X opening. Its
single high-on-empty diagnostic is on moving ray `tap(K+2)`. Preserve
the entire upper half from that ray eastward and translate onto the
stationary rail. Earlier rays and all corresponding receiver states
survive the splice. No translated contact requires a fresh row.

The appointment is half a period later than the generated marker.
At that odd tick the raw contact equals the complement of the marker.
The odd-time reader restores its polarity. Changing that one cell
at capture reverses the stationary verdict in both directions.
This intervention is a diagnostic outside the ordinary trajectory.

The exact half-period choice has a limitation. For any positive
visit, knowing the appointment and the initial tape length determines
every initial tape bit. At an opening after `K` commands,
`3 + 2V(input) + appointment` is divisible by `2^(K+1)`, and the initial
length does not exceed `K`. Thus distinct equal-width inputs cannot
share this exact calibration. This limitation applies to the timing
formula here.

## Verification

Import `Rule30.DoubleRelayBobbinTrackQuietAnchorStationCode`.
In `Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station`, see
`same_visit`, `earlier`, `boundary`, `flip_cell`, `unique` and `script`.

```sh
python3 -m research double_relay_bobbin_track_quiet_anchor_station
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_anchor_station.py'
lake build Rule30.DoubleRelayBobbinTrackQuietAnchorStationCode
```

The small replay uses the all-empty write table. Starting with X0,
the first pair of spans consumes eight commands. The second report
is high at `(3579,40559)`. Its low complement at `(4603,41583)`
gives a first fixed-site `01` at tick 108575. A one-cell intervention
keeps the detector dark through the replay horizon. Infinite silence
on the negative branch follows from the Lean proof.
