# One transport delay for all eight-rule inputs

The [three-high receiver](../../track_chime/trio/README.md) can use the same delay
of **73,400,319 ordinary Rule 30 ticks** for every input. No phase value
has to be sent to it. No input-dependent transport calculation is required.
The initial source has blank exteriors and an explicit immutable input.
Different raw tapes remain on distinct orbits under arbitrary space and
time translations.

The receiver result is conditional. A moving [Walker](../../forward_loom/spur/README.md)
still identifies actual high samples on the source. A sender must deliver
those events at the requested ports of a second circuit. The construction
does not connect these two circuits into one autonomous orbit.

## Header

Let u be the ordinary X-encoded input. Write this literal row, where the
vertical bars only show boundaries.

```
10 | u | 1 | padding | program data | 1
```

The padding contains 11 − ((length(u) + 1) mod 12) zeroes. One can
strip it and the delimiter without knowing u. The immutable block has
at most twelve extra bits beyond the [earlier header](../../track/origin/README.md).
The moving queue itself starts at exactly u. Its table is unchanged.

Let S be the original panel period, E the number of header bits added
ahead of the program data, and F = 2^E. The new period is F S. By
construction 12 divides E, so F is 1 modulo 35. With B the usual
little-endian octal body and m the elapsed Walker strobe count, the
physical read date is

```
D = 1 + F S (1 + B(u) + m).
```

Thus the immutable header already supplies the old
[input correction](../../track/triplet/README.md) of 11 (1 + B(u)) modulo 35.
The one remaining tick comes from booting the literal seed.
Adding 35 × 2^21 − 1 puts the pulse at the start of a 2^21-tick
receiver block while removing that extra tick modulo 35.

## Supply contract

Send each high once, in order. Additional waiting by a whole number of
35-block periods may vary independently between highs if delivery order
is preserved. Low dates require no transmission. In each requested
subslot the three cells at 162 through 164 must present the correct
Boolean signal. A bypassed subslot is unrestricted.

The receiver latches on three consecutive highs at phases 26, 23, 26.
The fixed test at −884 sees a report at some ordinary tick iff the
two-counter program halts. After latching, the receiver repeats the alarm
every 1,048,576 ticks. This includes detection from any sufficiently
late restart of the observer.

| Lean module | Checked result |
| --- | --- |
| [Align](../../../Rule30/DoubleRelayBobbinTrackAlign.lean) | Header inversion, orbit separation and exact preparation |
| [Walk](../../../Rule30/DoubleRelayBobbinTrackAlignWalk.lean) | Actual moving reads and dates |
| [Phase](../../../Rule30/DoubleRelayBobbinTrackAlignPhase.lean) | Block and phase agreement |
| [Route](../../../Rule30/DoubleRelayBobbinTrackAlignRoute.lean) | Order and phase suffice on the highs alone |
| [Supply](../../../Rule30/DoubleRelayBobbinTrackAlignSupply.lean) | Conditional receiver, both fixed interpreters |

## Replay

Run `python -m research double_relay_bobbin_track_align`. This uses a Walker
schedule and the physical receiver's register transitions. For payload
`010` and word `00000` the 906-bit initial row gives the following
decisive sequence. Word `00100` has the same width and no latch in
the displayed run.

| Command | Delivered phase | State after high |
| ---: | ---: | ---: |
| 200 | 26 | 1 |
| 210 | 23 | 2 |
| 220 | 26 | 3 |

The [tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_align.py) recompute
dates from the complete evolving tape, vary the transport delay and check
agreement with the old phase correction. The [Trio replay](../../track_chime/trio/README.md)
runs its separate physical final decision.
