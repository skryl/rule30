# A single moving edit reaches the western windows

[Link](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastLink.lean) ·
[Ray](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastRay.lean) ·
[Lock](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastLock.lean) ·
[Echo](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastLinkEcho.lean) ·
[Dual](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastDual.lean) ·
[Read](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastDualRead.lean)

Hold the appointments of the [western wire](../latch_duo_east_wire/README.md)
fixed. On the unedited row, the two windows described here give the
head and its complement. **Flipping just the moving bit at the original
read date forces a high in the previously silent window on every copy.**
The previously active window can stay active. The proof establishes a
causal effect on the receiver, without assuming that the edit produces
a well-formed run on a different input.

Use the wire's U, W, d, T and X. In one window, look for any high at
X−1 or X from T through T+d+4U−1. A low head leaves the entire
rectangle blank. A high makes at least one cell high. This holds
because two neighboring columns that are zero for h+1 consecutive
ticks force their entire initial cone to be zero. The cone here
contains the moving tap at the retry. Any edit that sets this tap
high must reach at least one of the two columns in time.

Use the same window shape a second time, moving both the date and
the sites east along the speed-one direction by J.

    m = 2^(2 − W mod 3)
    J = 4U·2^W m − 2U

The jump preserves both clock residues. It fits between consecutive
wire launches. The moving tap at the new window carries the opposite
bit. For an original high, this window reproduces the blank front,
since adding J cancels the 2U displacement. For an original low,
the moved tap alone forces an early high. This supplies complementary
reception on the honest run.

The intervention may be made at any earlier sample of the moving
ray. In particular it may be a single extra high at time zero,
at minus the tap distance. All earlier command ranks retain their
original moving samples. On an idle command even the exact witness
column and tick offset of the first window persist across copies.
The moving-frame recurrence doubles its return time at most once
per added ray, including after the edit.

The schedule still uses the original command clock. The two fixed
columns of one window move east between appointments. Absolute
readout times outside the windows are unclassified.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchDuoEastDualRead
python3 -m research double_relay_bobbin_track_latch_duo_east_link
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_latch_duo_east_link.py
```

The [small physical replay](double_relay_bobbin_track_latch_duo_east_link.py)
uses ray −3 of the single-cell seed, on two trials at ticks 9 and
11. Each trial and both interventions use directly evolved Rule 30
cones. At tick 9 the first window changes from all zero to a high
at tick 262145. At tick 11 the second changes from all zero to a
high at tick 327681. Both edited trials retain the other window's
high. This small example checks the mechanism separately from the
large Duo clock. The literal Duo statements are proved in Lean.
