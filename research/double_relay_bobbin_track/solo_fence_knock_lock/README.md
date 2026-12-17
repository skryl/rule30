# A periodic western tail cannot run the long pilot

For every job, the initial rows of [Fence](../solo_fence/README.md),
[Pair](../solo_fence_pair/README.md),
[Call](../solo_fence_call/README.md) and
[Knock](../solo_fence_knock/README.md) all **require an
aperiodic western tail**. This includes jobs that never halt. Even another
Rule 30 row reproducing Knock's raw site-11 column after any cutoff must
have an aperiodic west. See [allFour and sameColumn](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockNoTail.lean).

The obstruction concerns the ten-tick pilot and its length relative to
the start time. Other encodings, shorter pilots and different station
signals remain possible. A row giving just the same decoded answers
need not reproduce the raw column.

## A finite test for every proposed period

Measure depth d westward from site 11. Let b be a stage start, R the
Knock receipt, m a proposed depth beyond which the initial row repeats,
and p a positive spatial period. Whenever m + p ≤ b + 119, there is
a disagreement **already at time zero**.

```
m ≤ d < R     and     x(11−d) ≠ x(11−d−p)
```

[Barrier](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockBarrier.lean)
proves the bound. Stage starts grow without bound, so every fixed
choice of m and p eventually fails. One cannot obtain the infinite
row by retaining a finite patch and repeating any proposed tail.

## Why repeating the west prevents a report

1. The pilot displays nine highs and one low at site 11. The
   [tap bound](../../../Rule30/DoubleRelayBobbinTrackSoloFenceSparse.lean)
   gives at least 2b + 274 consecutive pilot samples from b.
   [Texture](../../../Rule30/DoubleRelayBobbinTrackSoloFenceTexture.lean)
   forces that many western cells at time b. The pattern repeats every
   155 sites. Each 31 sites advances its phase by two ticks.
2. If the indicated initial segment repeated with period p, locality
   would give period p from depth m + b up to depth R−b at time b.
   The forced segment reaches at least m + b + p + 155. Its overlap
   therefore suffices to continue the texture to depth R−b exclusive.
   [Overlap](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockOverlap.lean)
   proves this by stepping back 155 sites and p sites.
3. [Lock](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockLock.lean) shows
   that this segment forces the pilot through tick R−1, for **every**
   eastern continuation. A high station bit masks its eastern neighbor.
   At each pilot low the preceding nine highs have forced that neighbor
   low. A run of two station lows at R−2, R−1 is now impossible.
4. [Other receivers](../../../Rule30/DoubleRelayBobbinTrackSoloFenceKnockOther.lean)
   give the same contradiction for Call's three lows. For Fence and
   Pair the last low guard and the low at offset 9 of the next pilot
   are 12 or 11 ticks apart. Neither fits a single ten-tick pilot.

## Check a finite example

```sh
python -m research double_relay_bobbin_track_solo_fence_knock_lock
python -m unittest tests.python.double_relay_bobbin_track.test_double_relay_bobbin_track_solo_fence_knock_lock
```

Start with the repeating 155-cell west. Flipping only the initial cell
at depth 621 breaks that period first at depth 466. The first departure
from the pilot occurs at tick 621. The tests also check delayed pilots,
all eastern words through length three on a blank continuation, and
199 proposed periods on three actual Knock flights.
