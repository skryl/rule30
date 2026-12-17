# One low opens a Flare front

This is the [Lookout](../../flare/lookout/README.md) latch at a variable location.
Here we identify the forced six bits at release, prove entry into
[TrackFront](../../track/front_alarm/README.md) and time its stationary 010.

Place the [Flare](../../compass_queue/flare/README.md) medium strictly west of site
`a`, using bit `(2−a+i) mod 143` at site `i`. Put `0101` at sites
`a` through `a+3`, in increasing site order. Everything farther east
is arbitrary. Evolve by ordinary Rule 30.

At ticks `11k` inspect the single site `a+3`. Each high permits
another visit to the same location. The first low forces the whole
six-site word `011011`. One tick later the first departure from
Flare is at `a+2`, with TrackFront mark 28. This commits the westward
signal regardless of everything farther east.

At any fixed site `i ≤ a−14` with `a−i ≡ 1 mod 13`, the first temporal
`010` ends at

```
11k + 2(a−i) + 7.
```

Without a low, the entire western half continues the background
clock. At **every** site `i ≤ a−14` a break in eleven-tick periodicity
occurs iff some strobe is low.

For a separate causal test, force that first low high and leave every
other site unchanged. The gate rearms. The original appointment and
the next ten ticks are guaranteed clear. A later visit can still fire.

## Proof and replay

* [Wicket](../../../Rule30/CouplerWicket.lean) checks the eleven transitions
  of an eight-bit window, allowing either eastern neighbor at each tick.
* [Commit](../../../Rule30/CouplerWicketCommit.lean) certifies entry into
  [TrackFront](../../../Rule30/TrackFrontAlarm.lean).
* [Listen](../../../Rule30/CouplerWicketListen.lean) inducts over any number of
  visits and gives exact timing and the converse.
* [Veto](../../../Rule30/CouplerWicketVeto.lean) proves the diagnostic result.

With zeros to the east, these finite [replays](coupler_wicket.py)
use site zero throughout.

| a | Initial patch | First low tick | First 010 end |
|---:|---|---:|---:|
| 14 | 0101 | 220 | 255 |
| 27 | 0101111 | 44 | 105 |
| 14 | 01011110100010001 | 2101 | 2136 |

```sh
lake build Rule30.CouplerWicketVeto
python3 -m unittest discover -s tests -p test_coupler_wicket.py
```

The theorem accommodates an unknown firing date. The examples show
finite waits. It remains open whether this entrance admits arbitrarily
long waits with a later low, and whether a running compiled Track can
force that low exactly on exhaustion.
