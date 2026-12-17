# A halt report from two copies of a high and one older date

Each high [Walker](../../forward_loom/spur/README.md) sample has a second equal bit
on its own right-moving line. Supply the times of these two high cells,
in order. Drop any number of individual copies or complete pairs. The
listener sees only dates. No labels, clock rate, command numbers,
pair boundaries or low samples are needed.

Keep the first received time A. For each successive pair B and C of
received dates, including dates from unrelated commands, report at C if

```
2^13 × (C−B) < B−A < 3 × 2^29 × (C−B).
```

**Any report implies halting.** On a halting run every sufficiently late
intact pair from a high command produces a report. Thus arbitrarily rare
intact pairs at unbounded dates suffice. Every measured interval can have
a different gain between c and 2c for any common positive rational c.
The clock can start at any first received pulse. No extra pulses or
reordering are assumed.

The two readings are actual Rule 30 cells. An external Walker still
selects the commands, including lows, and locates both cells. Timing and
delivery remain external. This gives a specification for a sender and an
unbounded timing listener, with no proof of autonomous physical coupling.

## Physical source

Let S be the panel period, including the [literal input header](../../track/origin/README.md)
when present. At command k write U = S × 8^k. If the Walker reads at
time t and site x, also read at time t + 4 U and site x + 4 U. On the
tap of rank 3k+1 this is a full period. The second sample precedes the
next command's read even when the first command writes nothing. The
four high commands at offsets 0, 10, 20 and 34 of the repeating terminal
cycle all qualify.

## Why a wrong pairing is safe

Write W = U × 8^L for a tape of length L. The [span bound](../latch_anchor/README.md)
extends to either end of each doublet. No write leaves W unchanged.
Every productive command costs at least half the new W. A nonhalting
run has L ≥ 12 at every command. Consequently the true ratio of the
first duration to the second is at most 10 or at least 3 × 2^30,
even when a comparison crosses packet boundaries.

At every terminal high the length is 6, 8 or 10. A complete pair has
second duration 4 U. Once W exceeds its value at the reference date,
the true ratio lies strictly between 2^14 and 3 × 2^28. The margins
permit the factor-two measurement range.

| Lean entry | Result |
| --- | --- |
| [raw and literal](../../../Rule30/DoubleRelayBobbinTrackLatchOrderDoublet.lean) | Two genuine samples of one moving cell |
| [apart and outside](../../../Rule30/DoubleRelayBobbinTrackLatchOrderDoubletSpan.lean) | Chronology and live ratio exclusion |
| [sound and fires](../../../Rule30/DoubleRelayBobbinTrackLatchOrderDoubletGain.lean) | Unknown gain, arbitrary dropped copies |
| [late and recurring](../../../Rule30/DoubleRelayBobbinTrackLatchOrderDoubletCycle.lean) | All four terminal highs qualify |
| [ready, fixed and script](../../../Rule30/DoubleRelayBobbinTrackLatchOrderDoubletResult.lean) | High-only supply and halting on two fixed interpreters |

## Replay

Run `python -m research double_relay_bobbin_track_latch_doublet`. Keep only the
second high of each pair except for every ninth pair, where both survive.
With payload `010` and input `00000` the first 441 commands give reports
on commands 200, 274 and 360. The report at 200 crosses a pair boundary.
With input `00100` there are none. The
[tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_latch_doublet.py) reconstruct
both dates independently from the full current tape, and keep just three
pulses at the two distortion limits.
