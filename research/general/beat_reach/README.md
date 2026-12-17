# How far the eight-tick alarm reaches

The [Beat gate](../../coupler/beat/README.md) listens for two consecutive zeros at
one cell. Silence forces a growing region of the actual row to match
the pure period-80 clock **at every tick**. The entire initial region
east of the gate may be arbitrary.

For the anchor at site 1 put the detector at site 0, and initialize
each cell j through site 3 to `bit(j−1)`. The clock at tick t is
`bit(j−1+10t)`, with the low bit first in
`0xa29bac460f013fd922db`. For every natural k,

* A discrepancy anywhere through site `2+10k` at any tick `t ≥ 15k`
  guarantees a first report by tick `t+49k+8`.
* The detector stays silent forever exactly when all these regions
  match the clock forever from their respective start times.

This is a bound on the first report, which can precede the particular
mismatch. A listener only needs the current and previous bits at 0.
No scan of the growing region is performed by the receiver.

## Why the region grows

If the first nine eight-tick checks stay high, the twelve cells at
positions 3 through 14 spell `0xba2` at tick 15. The proof considers
all 65,536 sixteen-bit prefixes and admits a fresh unknown eastern
neighbor at every tick. This aligns the same clock ten sites farther
east and makes the new control high. Sliding the argument over the
remaining checks lets the proof repeat this step indefinitely.

[The finite calculation](../../../Rule30/BeatReach.lean) is reduced in the
Lean kernel. [Alignment](../../../Rule30/BeatReachSeal.lean),
[expansion and the time bound](../../../Rule30/BeatReachSignal.lean) and
[the equivalences](../../../Rule30/BeatReachResult.lean) cover arbitrary rows.
The [independent check](beat_reach.py) also exercises ordinary Rule 30.
For example, reversing the initial clock bit at offset 513 from the
anchor gives a discrepancy at site 327 at tick 495 and a first report
at 1,312.

```sh
lake build Rule30.BeatReachResult
make orbit_fast
python3 -m unittest discover -s tests -p test_beat_reach.py
```

An arbitrary live computation would have to preserve this expanding
region until termination. The result gives a test for such a
construction and rules out persistent fixed-site activity on a
silent branch. It does not supply the computation.
