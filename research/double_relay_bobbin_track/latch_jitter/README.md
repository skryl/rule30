# A listener for missed and imprecise readings

A timestamp may be lost entirely. Every received timestamp may also
have an independent integer error. Under the bounds below, the listener
returns **the exact sequence of decisions** from the
[launch](../latch_cache/README.md) or
[strobe](../latch_strobe/README.md) detector.
It stores one unbounded integer. The receiver gets each noisy
timestamp, with no command number, table, timing origin, error
estimate or notification of a lost observation.

For the fixed eight-rule interpreter,
[Jitter.Origin.raw](../../../Rule30/DoubleRelayBobbinTrackLatchJitterOrigin.lean)
applies directly to the [literal clock](../../../Rule30/TrackOriginClock.lean).
Reports occur arbitrarily late exactly when the supplied two-counter
program halts on its supplied initial configuration. No report can
occur in the nonhalting case. Once a halting run settles, every group
of twenty retained intervals includes a report.

## Timing assumptions

Let `r(i)` be the source command number of retained observation `i`,
starting with `i=0`. Any strictly increasing infinite sequence works.
Set `R` to the binary logarithm of the Queue panel period. The fixed
first appendant and the eight-entry header imply
[R ≥ 284](../../../Rule30/DoubleRelayBobbinTrackLatchJitter.lean). A common
multiplication of all times by `2^e` and a change of time origin are
allowed. For the literal input, add the raw tape length plus one to
`e`. The initial offset of that construction cancels from intervals.

The table gives the **exponent** of the maximum absolute error.
Thus an entry of 281 allows either sign and magnitude through
`2^281`, inclusive. Subtraction in the argument of `r` floors at zero.

| Clock | First two observations | Each later observation i |
| --- | --- | --- |
| Launch | 281 | R + e + 3 r(i−20) − 3 |
| Strobe | 282 | R + e + 3 r(i−21) − 2 |

The guarantee concerns absolute errors in integer dates, with all
recorded dates nonnegative. It allows arbitrary deletion and
independent errors within these bounds. It assumes genuine samples
from the external moving reader. The listener does not address
inserted samples, arbitrary clock drift or a stationary Rule 30 alarm.

## Why the rounding works

Let `q = 2^d` denote the current resolution and `t` the saved noisy
date. Pack both into one positive integer

```text
S = q (2 floor(t/q) + 1).
```

The lowest set bit of S gives q. The saved reference is
`(S−q)/2`, which differs from t by less than q. With both endpoint
errors at most q, the measured interval is within 3q of the true
interval. Round to a multiple of 8q. The clock guarantees that the
true interval is such a multiple. This recovers the exact interval,
even across arbitrarily many missing dates.

For an exact interval D opening at source command k, the number
`v` of trailing zero bits of D equals `R + e + 3k` on the launch
clock. For strobe dates add one when the opening head is high and
three when it is low. The receiver uses only `v`.

* Initialize d to the first column of the error table.
* If the exact classifier retains the old reference, set `d = v−3`
  and coarsen the reference using S alone.
* On a replacement, save the new date with `d = v+57` for launches
  or `d = v+4` for strobes. A launching replacement spans at least
  twenty commands. A [strobe replacement](../../../Rule30/DoubleRelayBobbinTrackLatchJitterStrobe.lean)
  spans at least three, even when it does not report.

[Jitter.exact](../../../Rule30/DoubleRelayBobbinTrackLatchJitterRun.lean) and
[Jitter.Read.exact](../../../Rule30/DoubleRelayBobbinTrackLatchJitterStrobeRun.lean)
prove that the resolution remains sufficient and each decision
agrees with the exact receiver. In Lean, decision `i` closes on
observation `i+1`. Python reports the index of that closing date.

## Replay

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchJitterOrigin Rule30.DoubleRelayBobbinTrackLatchJitterRun
python3 -m research double_relay_bobbin_track_latch_jitter
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_jitter.py'
```

The demonstration uses the literal external schedule for payload
`010`. It keeps source indices
`0, 1, 9, 16, 58, 201, 205, 220, 221, 222, 256, 513, 2049`
and alternates between the positive and negative error limits.
Input `00000` gives reports at retained indices 8, 10, 11 and 12.
Input `00100` gives none. The tests also check every reconstructed
interval against its exact counterpart for random omissions, unknown
offsets and powers of two, both extreme signs, and random errors.
