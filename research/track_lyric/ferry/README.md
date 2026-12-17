# One live register at the stationary port

Two more bits per cell on the [reusable signal line](../console/README.md)
let the input port keep **one scalar register** throughout the live run.
On a successful report this register never needs to be decoded. On a
live visit the arrival time of one additional physical pulse determines
the next delay.

Import `Rule30.TrackLyricWestProbeFerryCM`. Names here are relative to
`Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry`. Theorems `fixed`
and `twin` transfer both complete eight-phase compilers on all CM2
tables and starts. `genuine` and `unchanged` identify precisely the
same positive event at the same tick as the earlier console.

The observed cells remain the ordinary Rule 30 pair at sites 0 and 1.
The signal line is a separate 37-bit-per-site machine requiring
unbounded space. Initial length calibration, the live register and the
operation computing a fresh delay from that register remain outside
Rule 30.

## Erasing early returns

At a final occupied packet at lane j, relative time D+j, send one
copy west at speed one and a second at half speed. The first copy
uses the occupancy wire already present. The second uses two new
bits per site. On meeting, the fast signal erases any arriving slow
copy. A freshly emitted slow signal survives its own fast departure.

At lane x, the slow signal from j arrives at D+3j−2x. A fast signal
from k arrives at D+2k−x. If j < k the paths meet at x = 3j−2k,
provided this is nonnegative. Any slow arrival late enough to reach
the origin at or after completion, D+2(D−1), satisfies 3j ≥ 2(D−1).
Consequently every later occupied lane k ≤ D−1 can catch it.

Let H be the highest occupied lane. Only the slow return from H can
survive at or after completion. If H > 0 then for *every* such tick u,

    slow(u) = 1  iff  u = D + 3H.

This is `selected`. The backward induction on physical paths is in
`path`. The extra channels use the same local reset rule as before.
`safe` and `listen` verify them on an arbitrarily dirty line.

## One register and a finite control

The register counts down to zero, admitting raw pairs after the cue.
It then counts up from the last admitted packet. The ordinary color
test can already report at completion. On live inputs a single flag
records completion, and the port listens for the next slow return.
On a genuine capture, 2D < 3H < 3D (`height`). This return arrives
strictly later with the register at 3H. Reload the register with the
previous delay function evaluated at H minus 3H. No earlier depth or
command count is stored.

`room` proves that enough time remains for the next cue on the full
tables. `commanded` verifies every capture of the same continuous
bank. `heard` rules out a spurious report even on an infinite run.

## Reproduction

```sh
python -m research track_lyric_ferry
python -m unittest discover -s tests -p 'test_track_lyric_ferry.py'
```

The replay uses the single-rule 1 control with tape 1, starting from
37 dirty cells. Both visits are live. The raw input is sampled before
the auxiliary check, which advances the whole bank tick by tick.
Independent checks compare against the older console and the source
state after the run. The older console's timing fields are discarded
at every tick.

| Final sample | Completion | Surviving pulse | Counter at pulse | Report |
|---:|---:|---:|---:|---|
| 35,904 | 85,054 | 91,107 | 55,203 | no |
| 290,368 | 683,582 | 727,267 | 436,899 | no |

This small example fits the continuous timing constraint. It does
not test a full CM2 encoding. The universal claims are the Lean
theorems above.
