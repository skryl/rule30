# A timing alarm that stays sound through arbitrary outages

Take the **first received** date A as a permanent reference. On each
subsequent pair of retained dates B and C, report at C if

```
(C-B) << 20 < B-A < (C-B) << 32.
```

The input is a sequence of [Queue launches or Walker reads](../latch_order/README.md),
including [literal reads](../../track/origin/README.md). No command numbers, missed
pulse counts, absolute origin or time units enter the test. Each measured
gap can have a different gain in the same interval [c, 2c] for any
positive rational c. There are no inserted dates or reorderings.

* Any report certifies halting, **regardless of deletions**.
* During any terminal cycle take A at or before offset 34. Retain B and
  C in the last six dates, offsets 35 through 40, with C at least 38.
  This suffices even with no intervening reports. Offset 40 is the
  beginning of the next cycle.
* Any sufficiently late burst of 41 received dates, each step spanning
  at most three real commands, guarantees a report on a halting run.
  The first date A may be far older. Unboundedly many such bursts suffice
  for repeated detection. With complete loss of informative pairs, a
  positive case can remain silent.

This is an external receiver with unbounded timing storage. Recognition of
an authentic pulse on ordinary ticks is still required.

## Why missing commands cannot create a false alarm

For command i let U be the panel period times 8^i and W = U × 8^L,
with L the current tape length. One nonempty appendant multiplies W
by at least eight and takes at least half its new value in ticks.
All other commands leave W unchanged and take at most 24 U ticks each.

[Step](../../../Rule30/DoubleRelayBobbinTrackLatchOrderSparse.lean) and
[span](../../../Rule30/DoubleRelayBobbinTrackLatchOrderSparseSpan.lean) give the
following bounds on **every** interval. With W and U evaluated at the
right endpoint, its duration is at most 2 W + 4 U. Either W is unchanged
and the interval costs at most 4 U, or it costs at least W/2.

A nonhalting queue always has length at least 12. If the first
interval includes a productive command but the second has no write,
the ratio of the first duration to the second is at least 2^33. In
all other cases it is at most 12. The [last terminal write](../../../Rule30/DoubleRelayBobbinTrackLatchOrderSparseTail.lean)
instead gives a ratio strictly between 2^21 and 2^31 under the conditions
above. Factor-two uncertainty leaves these cases disjoint.

[Soundness](../../../Rule30/DoubleRelayBobbinTrackLatchOrderSparseGain.lean) ·
[Burst guarantee](../../../Rule30/DoubleRelayBobbinTrackLatchOrderSparseBurst.lean) ·
[Fixed, Script, literal clock](../../../Rule30/DoubleRelayBobbinTrackLatchOrderSparseResult.lean)

## Reproduce

Run `python -m research double_relay_bobbin_track_latch_anchor`. On literal
payload `010`, input `00000`, keeping only pulse indices 0, 235, 240
reports on 240. Choosing 0, 235, 399 misses. Restarting at 9 and keeping
only 398 and 400 reports on 400. Input `00100` remains silent in all
three trials. The [tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_latch_anchor.py)
include independent endpoint distortions and irregular outages.
