# Three consecutive dates reveal the latch

Keep the last three consecutive timestamps from either [Queue launches or
Walker reads](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_ORDER.md). Call their two
positive gaps `a` and `b` in that order. Report on the third timestamp if

```
(b << 26) < a < (b << 45).
```

No pulse labels, initialization time, absolute rate or command index are
required. Every report is sound. On a halting run, every sufficiently late
block of 42 consecutive dates contains a report using only dates in the
block. This holds after any restart, even if the gain of each individual
gap varies independently within a common range `[c, 64c]` for any positive
rational `c`. The test uses unbounded timing measurements. It assumes a
stream of command pulses and does not extract them from ordinary Rule 30 ticks.

## Why this band works

Each real gap is `period × 8^j × (factor + extra)`. The extra is zero
for launches and 21 for reads. The factor is 3 on low bits, 1 on a high
with empty output and `1 + 8^L body(output)` on a productive high.
Here `L` is the queue length before the command. The body stores digits
4 and 6 in little-endian octal.

* Every high has at least five following lows, including at the end of
  the pending word. The input and each of the eight rules preserve this
  condition. A [nonhalting run](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_READER.md)
  has at least two pending highs at every command, so `L ≥ 12`.
* On that run a productive high writes at least eight digits. Its factor
  is at least `2^59`. The next command is low, so the observed ratio
  is at least `2^59 / (64 × 8 × 24)`, strictly above the band. Other
  commands have ratio at most `64 × 24 / 8`, strictly below it.
* At offset 34 of each 40-command terminal cycle the queue has length
  six and the write length is eight. The factor lies in `[2^41, 2^42)`.
  Even the smallest ratio `2^41 / (64 × 8 × 24)` exceeds the lower
  threshold and `64 × (2^42 + 21) / (8 × 3)` is below the upper one.
  This supplies a hit in every 40 consecutive starting positions.

[Guard](Rule30/DoubleRelayBobbinTrackLatchOrderGuard.lean) proves the
spacing invariant. [Band](Rule30/DoubleRelayBobbinTrackLatchOrderBand.lean)
proves the nonhalting bounds. [Spot](Rule30/DoubleRelayBobbinTrackLatchOrderSpot.lean)
proves `Order.spot_sound`, `spot34`, `spot_window`, `fixed_spot` and
`script_spot`. These cover both fixed-table two-counter compilers.

## Distinct input orbits

The [literal eight-rule installation](TRACK_ORIGIN.md) places the raw input
in the eastern header. A common shift and a power-of-two multiplier relate
its read dates to the original strobe dates. [Literal](Rule30/DoubleRelayBobbinTrackLatchOrderLiteral.lean)
absorbs that multiplier into the unknown rate and cancels the shift.
Theorems `literal_sound` and `literal_window` apply here unchanged.
The earlier [three-decrease test](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_ORDER.md)
also retains its exact terminal cadence at gain range `[c, 2c]`.

## Replay

Run `python double_relay_bobbin_track_latch_band.py`. For the small
payload `010` with initial word `00000`, the first 441 dates report at
indices 236, 276, 316, 356, 396 and 436 on both streams. Alternating
between gain 64 and 1 gives the same list. Word `00100` gives no reports.
The example counts the first pulse as zero. The guarantee allows earlier
or additional reports on halting runs. Missing pulses can change the ratios.
For arbitrary deletion with exact dates, use the
[launch cache](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_CACHE.md) or
[strobe cache](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_STROBE.md).
