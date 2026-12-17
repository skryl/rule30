# Three western cells per hop and one stationary reading

[Resume](../post_resume/README.md) uses 64,361 western
cells for each hop in addition to its terminal receiver. The
[seam calculation](../post_seam/README.md) locates one
raw high marking that receiver. We can test a replacement with **just
3k western cells at launch and one stationary reading**, where k is
the number of hops. In particular, no part of the terminal receiver
is specified at launch by this test.

For round n take the original launch tick t and hop count k. A
competitor passes the launch test when both conditions hold.

* At tick t, sites 160+k through 164+k have the form 01u0b. Both
  u and b are unrestricted. They can differ from those on Resume.
* The 3k sites immediately west of this aperture agree with the
  homogeneous courier. The remaining western and eastern sites are
  unrestricted at that tick.

Read site −884 once at tick t + 64,360k + 14,520.
[Seam.shortTest](../../../Rule30/DoubleRelayBobbinTrackPostSeamShort.lean)
proves the following, for any of the Resume emitters.

* The original infinite row passes the launch test and gives one at
  every appointment, including appointments with a low payload.
* For each fixed row with an eventually periodic western exterior,
  at every sufficiently late appointment passing the launch test
  forces a zero.

This high marks the preparation. It does not identify a halt. The
proof leaves open other ways to convey the generated payload or to
produce the later halt signal.

## Why 3k is enough

Take a positive period p after b cells for the competitor's initial
western side and a positive period q after a cells for the courier.
At launch, in coordinates relative to 160+k, the competitor is
periodic to the left of −(b+t+160+k). If it agrees with the courier
for the first b+t+160+k+a+pq cells, the overlap contains one full
common period. [Seam.extendBody](../../../Rule30/DoubleRelayBobbinTrackPostSeamThin.lean)
therefore gives agreement on the entire western half-line.

Now the [masked dispatch](../../../Rule30/DoubleRelayBobbinTrackPostPure.lean)
delivers u AND b, and the homogeneous courier continues. The raw column
at −884 follows the reference through 15,337 ticks after landing.
The reference is zero at offset 14,038. The terminal station produces
one there.

On the Resume calendar, k ≥ n and 139t ≤ 140(k+126). Thus 3k
covers the needed overlap whenever n ≥ 2(300+a+b+pq). Only the
threshold depends on the two periods.

## Physical checks

The [four small flights](double_relay_bobbin_track_post_seam_short.py)
have one hop apiece. The replay compares the original finite receiver
supply, a second hop standing in for the continuing courier, and an
edit to the initial receiver supply at −15,404 minus the receipt time.
It checks all 14,039 readings at −884 from landing through the pulse.
The three runs agree throughout the first 14,038 readings. Only the
ordinary receiver gives a final one.

| Aperture | Delivered | Receipt | Initial edit | Pulse tick |
| --- | --- | ---: | ---: | ---: |
| 01000 | 01100 | 64535 | −79939 | 79055 |
| 01001 | 01100 | 64541 | −79945 | 79061 |
| 01100 | 01100 | 64535 | −79939 | 79055 |
| 01101 | 01101 | 64541 | −79945 | 79061 |

All earlier command samples, the three-cell strip, launch aperture
and delivered five-cell command agree across each triple of runs.
The finite checks exercise the physical distinction. The unbounded
threshold is proved in Lean.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostSeamShort
make orbit_fast preload_fast
python3 -m research double_relay_bobbin_track_post_seam_short
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_seam_short.py -v
```
