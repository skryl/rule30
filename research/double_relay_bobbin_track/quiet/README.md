# A moving halt signal that survives missed samples

Every finite two-counter program and input gives a finite patch of
Rule 30 with blank exteriors. The same external reader samples **one
cell per command** even when the [eight-rule queue](../overview/README.md)
is empty. If the queue first empties on command K, the first 13-command
window of all lows starts at K−9. Every later window also passes.
An infinite run has no such window.

[Fixed.quiet and Script.quiet](../../../Rule30/DoubleRelayBobbinTrackQuietFixed.lean)
allow any finite number of missed readings on each command, without
a uniform bound. Each accepted bit must actually be read. A separate
listener may inspect any unbounded set of complete windows, however
sparse. The [snapshot version](../../../Rule30/DoubleRelayBobbinTrackQuietRow.lean)
tests the same condition at thirteen sites on **one** row.

The clock is external and maintains two unbounded integers. No stationary
device on this orbit is known to generate these visits. The rows are
moving frames of the same two-cell seed at different starting ages.
An occurrence without its timing information does not certify halting.

## The clock

Use the [adjacent pair](../../../Rule30/TrackBeaconClock.lean) at −1 and 0.
Tap r is the rightmost coordinate where the seed and its right-moving
frame after 2^r ticks differ. A delay of 2^r complements that tap.
A delay of 2^(r+1) restores it.

Read a binary tape w as the little-endian number V(w), counting
trailing zeros as insignificant. Install the pair's moving frame at
age A = 3 + 2V(w). Its support extends from −1−2A to 0. Each input
letter is an eight-bit X record of value 1 or 2. Thus the number of
base-256 digits of V(w), multiplied by eight, gives the starting tape
width. [Size recovery](../../../Rule30/DoubleRelayBobbinTrackQuietPatch.lean)
uses the leftmost occupied coordinate in the supplied finite patch.

Set elapsed E = 0 and write cursor L = starting width. On command k
starting at zero, put d = 2^k. Read at tick E+d and site
E+d+tap(k+1). Call the result b. Let v be the appendant for k modulo
eight if b is high, otherwise the empty word. Advance with

```text
E ← E + (1 if b else 3)·d + 2^(L+1)·V(v)
L ← L + length(v)
```

The [invariant](../../../Rule30/DoubleRelayBobbinTrackQuietReader.lean) is
A+E = d·(3+2V(current tape)). At the sample this becomes
2^(k+1)·(2+V(current tape)). The bit at the tap is the head or zero
on empty. The same zero update works forever after exhaustion.

A missed read may be retried at any later tick differing by a multiple
of 4d, with the same moving offset. [Retry](../../../Rule30/DoubleRelayBobbinTrackQuietRetry.lean)
carries forward the cumulative number of losses, so all visits remain
strictly ordered. Elapsed E stays nominal. The delayed sample itself
drives the update.

## A simultaneous test

At command k, the thirteen sites have moving offsets tap(k+1) through
tap(k+13). Take them all at tick E+(16381+16384r)·d for any r ≥ 0.
While the previous samples are low, this agrees with each successive
predicted sample modulo its own period. A first high therefore breaks
the test, even if later sites differ from later commands.

[Window](../../../Rule30/DoubleRelayBobbinTrackQuietWindow.lean) uses the
twelve-zero maximum between highs and the nine-zero maximum after the
last high. The [last phase-six command](../timing/README.md)
is high exactly ten commands before the end. This gives the exact
onset of the uninterrupted low tail.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietFixed
python3 -m research double_relay_bobbin_track_quiet
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_quiet.py
```

The small replay evolves an exact 128-ray moving band through every
literal tick. For a fresh phase-six launch on `1000000000`, the first
snapshot at tick 16381 reads `1100000000000`. The next at tick 32763
is all low. The phase-six example is a separate terminal fixture. The
tests also run normal phase-zero starts and an already empty queue.
