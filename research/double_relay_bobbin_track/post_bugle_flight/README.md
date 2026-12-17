# A fixed 24-sample alarm after an arbitrarily long flight

A gate computes the AND of two raw input cells. A [Courier](../../track_chime/courier/README.md)
then carries the result west for any positive number k of hops. The
[Bugle](../post_bugle/README.md) station receives and
keeps it. An observer tests the **same 24 literal bits** in the column
at −884 at every possible start, including during transport.

* If either input is low, there is no match at any time.
* If both are high, the matches start at exactly
  `64360 k + 482 + 138628 n` for all nonnegative n.
* Complement just the received bit at **site 164 on tick 64360 k**.
  This exchanges the two outcomes, with the detector running from
  tick zero on the entire edited trajectory.

The detector receives no hop count or timing information. The input
uses one five-cell aperture `01a0b` starting at `160+k`. All four
choices of a,b share the entire western preparation, and the sites
east of b can be arbitrary. A finite encoding exists for each k,
with both periodic backgrounds common to all four cases. Its western
period can depend on k. This is one flight and autonomous repeated
storage of its result. It does not yet supply successive independent
bits or a common western period for all distances.

## The test

At candidate start s require highs at offsets **0, 64360, 64361**.
Also require the 21-sample wide [Apex Beacon](../../tag_relay_apex/beacon/README.md)
at offset 191329. This means seven bits `0111001` there, followed by
the fourteen fixed high probes. The last sample is at offset 196570.
Thus the first positive window completes 197052 ticks after receipt.
The full 5242-bit Beacon word can replace the 21 probes unchanged.

Write T for the receipt time. Up through any candidate with
`s + 138146 ≤ T`, [the moving carrier](../../../Rule30/DoubleRelayBobbinTrackPostBugleFlightCarrier.lean)
still gives the [Cue](../post_cue/README.md) relation

```
column[s+64361] = column[s] XOR (column[s+64360] OR column[s+128720]).
```

If the first two probes are high, the third must be low. The relation
is needed only on this initial interval. It follows by comparison
with a continuing courier, using the 64361 sites per hop already
present in the flight's initial western control.

After that interval the trailing Beacon start is strictly later
than T+53183. The exact all-tick Bugle theorem leaves only
`T + 53183 + 138628 m` on a high, with m at least 1. Subtracting
191329 gives the stated match starts. All three leading probes really
are high there. They are fixed samples in turns one and four of
the preceding visit. The same argument covers every candidate window
straddling a diagnostic edit, using the new gate only after delivery.

## Verification

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight`.
Modules share the prefix `Rule30/DoubleRelayBobbinTrackPostBugleFlight`.

| Module | Key results |
| --- | --- |
| Carrier | `receipt`, `bit`, `tooEarly` |
| Triple | `samples`, `recurring`, `located` |
| Input | `difference`, `activation`, `quiet`, `late`, `bounded` |
| Encoding | `install`, `complete` |
| Edit | `after`, `intervention` |

```sh
lake build Rule30.DoubleRelayBobbinTrackPostBugleFlightEdit
make orbit_fast preload_fast
python3 -B -m research double_relay_bobbin_track_post_bugle_flight
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_track_post_bugle_flight.py
```

For a three-hop flight, the input `01101` gives the first two
guarded starts 193562 and 332190. The unguarded Beacon candidates
are 246263, 384891 and 523519. Clearing just the received bit at
193080 suppresses the matches. The tests also check the opposite edit,
all four initial ports, nonblank eastern data, and necessity of each
guard probe on a synthetic recording.
