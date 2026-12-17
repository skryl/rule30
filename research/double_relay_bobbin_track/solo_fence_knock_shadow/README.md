# Recovering two boundary histories from one short recording

The [Knock receiver](../solo_fence_knock/README.md)
announces visits on a single fixed site. Its **installer** used to
take two moving signals through the entire time before launch. It can
now reconstruct both and manufacture the same wire using just one
short recording on the adjacent ray. It can even record on a provisional
row with arbitrary contents west of the tap.

For one scheduled stage let d be the tap coordinate, u = 11−d its depth,
T the ordinary launch time, i the command rank and P the header period.
Set q = P·2^(3i+1). The recording consists of **2q+1 bits** at site
d−1+t for t = 0 through 2q. The [size bound](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockFilm.lean)
is

```
28 (u + 28) (2q + 1) ≤ T.
```

The previous input was 2T bits, so the reduction factor grows without
bound down the sequence of visits. The installer still needs the
appointment geometry. This result compresses its input histories,
leaving the 2(T−u) physical control cells and the infinite western
preparation unchanged. The recording can disclose the launch value.

## Why one ray suffices

Write A and B for the two moving signals at d and d+1. Let Z be the
recording at d−1. Rule 30 gives an exact difference rule

```
H(t) = Z(t) XOR Z(t+1) = A(t) OR B(t).
```

After q ticks in the moving frame the rightmost change is at d.
Left permutivity preserves that difference, so A(t+q) = !A(t) and
B(t+q) = B(t) for every t. This gives a 2q-periodic H from the
recording. In particular **B(t) = H(t) AND H(t+q)**. See
[Shadow](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockShadow.lean).

When B(t) is low, A(t) is just H(t). When B(t) is high,
A(t) is the complement of A(t+1). The second case cannot last
q ticks because q is even and A must change after q ticks.
This [bounded backward calculation](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockDecode.lean)
determines every A(t). It also explains why changing Z(0) cannot
affect the reconstruction. It merely complements all of Z.

## Reproduce

```sh
python -m research double_relay_bobbin_track_solo_fence_knock_shadow
python -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_solo_fence_knock_shadow
```

Both finite replays use the earlier copies from Knock, with d = 2
and q = 128. The bound above applies to the full scheduled launch.
The shorter copies exercise the actual installed cells.

| Input | Full launch | Earlier copy | Recording | Wire cells compared |
| --- | ---: | ---: | ---: | ---: |
| 1 | 335104 | 3584 | 257 | 7150 |
| 10 | 332160 | 640 | 257 | 1262 |

The [tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_solo_fence_knock_shadow.py)
compare every recovered bit on 31 finite patches and three clock ranks,
including continuations past the end of the recording. Separate checks
change the provisional western patch, compare the histories through
the original launch horizon and rebuild each shorter wire.
