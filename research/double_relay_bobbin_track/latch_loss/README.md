# Three dates with lost pulses and a drifting clock

Start anywhere in the Queue launch, Walker strobe or [literal strobe](../../track/origin/README.md)
stream. Keep any three consecutive **received** timestamps. Write a and b
for the measured first and second gaps. Report on the last pulse if

```
(b << 20) < a < (b << 38).
```

The receiver needs no sequence numbers or gain estimate. The following
conditions describe the input to the receiver.

* The three timestamps span at most six commands. Losing up to two
  consecutive pulses always obeys the bound. Alternating strides 5
  and 1 works too.
* The gains of the two measured gaps differ by at most a factor of two.
  The gain may double at every step forever. There is no global range.

Under these conditions a report implies the two-counter program halts.
If it halts, every sufficiently late block of 42 retained timestamps
has a report using only timestamps in that block. The detector operates
on an external stream. Finding the authentic pulses on an ordinary Rule 30
orbit still requires a reader. With no losses the [original band](../latch_band/README.md)
allows greater distortion.

## Separation

Let U(j) be the panel period times 8^j. A low bit or a write of zero length
takes at most 24 U(j) on either clock. All such commands in an interval
ending at b together cost less than 4 U(b), by geometric growth.

If there is no productive high in the first interval, its true length
is at most four times that of the second. Otherwise let j be a productive
high there. At least five lows follow it. The second interval therefore
contains only lows, and its true length lies between 24 U(j) inclusive
and 2^20 U(j) exclusive.

* On a nonhalting run the first interval costs at least 2^59 U(j).
  The ratio is at least 2^39 before distortion.
* At terminal offset 34 the write costs 2513169809409 U(j), plus
  21 U(j) for strobes. Counting all the surrounding low steps in the
  first interval gives a true ratio strictly between 2^21 and 2^37.

The gain allowance leaves these cases disjoint. At least one of 40
successive pairs of retained gaps encloses offset 34 in its first gap
once the latch has settled.

[Span bounds](../../../Rule30/DoubleRelayBobbinTrackLatchOrderMiss.lean) ·
[Ratio bounds](../../../Rule30/DoubleRelayBobbinTrackLatchOrderMissBounds.lean) ·
[Drift and soundness](../../../Rule30/DoubleRelayBobbinTrackLatchOrderMissDrift.lean) ·
[Fixed, Script and literal installations](../../../Rule30/DoubleRelayBobbinTrackLatchOrderMissResult.lean)

## Replay

Run `python -m research double_relay_bobbin_track_latch_loss`. Keep only every
third strobe of the literal installation with payload `010`. For `00000`
the original command indices of reports through 440 are 216, 240, 255,
279, 318, 336, 360, 375, 399 and 438. For `00100` there are none. The
detector may also fire at other writes on a halting run. The
[tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_latch_loss.py) exercise
both limits on distortion for all local loss patterns on these examples.
