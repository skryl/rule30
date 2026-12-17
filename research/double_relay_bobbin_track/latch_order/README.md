# Recognize the halt loop by the order of the gaps

Receive one pulse at each Queue launch, or one at each Walker read.
The listener may start at any command with empty memory. On the third
pulse it can compare the first two elapsed intervals. Record a one if
the **second interval is shorter**. Keep making this comparison with
every new pulse. Report when the current comparison and those ten and
twenty comparisons earlier are all ones.

This works on [both fixed eight-phase latch interpreters](../latch/README.md).
If the machine runs forever there are no reports. If it halts, the
listener eventually reports exactly once every forty comparisons.
The test needs no command numbers, clock phase or data values.

There is a common unknown positive scale. Each observed interval
may independently take any value between one and two times its
scaled duration. Equivalently the device can tolerate independent
errors of up to one third in either direction around the same nominal
rate. The scale cancels, so units need not agree with Rule 30 ticks.

This receiver assumes **consecutive** timestamps. For arbitrary missed
launches use the [one-date cache](../latch_cache/README.md)
with precise timing instead. Both inputs still come from an external
moving reader. A physical comparison of two unbounded intervals is
a separate requirement from the final finite Boolean history.

## Reason for the large margins

Let S denote the panel period times 8^j at command j. At a launch,
a low gives a gap of 3S. A high gives at least S. For the Walker
read stream add 21S in either case. At the next command S multiplies
by eight. Thus after a low, even twice its gap is smaller than the
next one. This proves [one-sided safety](../../../Rule30/DoubleRelayBobbinTrackLatchOrder.lean)
even during a write.

On the terminal loop, highs at offsets 0, 10, 20 and 34 each write
an appendant. Each gap is at least 2^41 S and is followed by a low
whose gap is at most 192S. Even doubling that following gap leaves a
strict decrease. The [source calculation](../../../Rule30/DoubleRelayBobbinTrackLatchOrderTrain.lean)
and [transfer proof](../../../Rule30/DoubleRelayBobbinTrackLatchOrderResult.lean)
show that no other comparison can give a false three-high report.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchOrderResult
python3 -m research double_relay_bobbin_track_latch_order
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_latch_order.py
```

For the short table with P = 010, input 00000 yields reports on
pulses 222, 262, 302, 342, 382 and 422, counting the initial pulse
as zero. Input 00100 stays quiet. The replay computes the raw
eight-rule clock algebraically. The tests include all forty restart
offsets, a translated origin, independent interval errors and the
literal extrema of the error band.
