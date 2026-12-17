# Two early warnings on one direct Rule 30 cell

[Source constraint](../../../Rule30/TrackVoltageUnique.lean) · [Raw sample](../../../Rule30/TrackVoltageRaw.lean) · [Clocked detector](../../../Rule30/TrackVoltageCounter.lean) · [False pairs](../../../Rule30/TrackVoltageEcho.lean)

Each of three fixed eight-rule [Track](../../double_relay_bobbin_track/overview/README.md)
compilers for arbitrary finite two-counter programs gives an exact
**externally clocked** early warning. A halting run has two hits,
30 and 10 ordinary cyclic tag commands before the first empty tape.
Every command in an infinite run misses.

Only one current data cell is read per command, with no reference
value. The read is still at a moving, variable-time address. The
observer measures the same two edge indices as [Span](../span/README.md).
It needs the literal header to choose the following delay. The
separation between these observations can grow without bound.

## The test

At the launch row, let j and m be the indices of the lowest and
highest set bits of the distance from the header origin to the
westernmost one divided by twice the header period S. Wait S·2^j
ordinary ticks. Sample the tap of order j+1, moving one site east
per tick. Its coordinate is the rightmost difference of the seed and
the row after S·2^(j+1) ticks in these moving coordinates.

**Flag a high if m − j is 11.** The test ignores the appendant
and phase. Follow [Span](../span/README.md)'s delays from the launch.
The sample comes no later than the next launch.

## Why it works

The launch age a is 2^j (2 B(v) + 5) for bijective binary body B
of tape v. The probe age is

    a + 2^j = 2^(j+1) (B(v) + 3).

The tap is initially zero and alternates at multiples of 2^(j+1)
strobes. Thus it gives a raw one on a high head or the empty tape.
The span difference of 11 forces length ten, excluding empty.

The length constraint fixes phase modulo four. A high in that
phase has to come from an intermediate Y record. The unconsumed
part and all following complete records can fit ten cells only
as `1000000000`. The two phases of this tape are exactly the
[30-command warning](../../../Rule30/DoubleRelayBobbinTrackThree.lean) and
the [10-command pulse](../../../Rule30/DoubleRelayBobbinTrackClosing.lean).
The first triggers the three-high sequence. Both are guaranteed
on a halting path for each of the three compilers.

## Why the gap cannot replace the clock

Both warnings have B = 1024. Their absolute strobe ages are
2053·2^j, where the indices differ by twenty. The raw data cell
is high at 2054·2^j. The launch rows are separated by exactly
S·2053·(2^20 − 1)·2^j ordinary ticks for the first index j.

`Beacon.spurious` proves that **every** input reaches both whole
moving rows with this exact separation arbitrarily late. Without
command authentication even the pair is insufficient. This does
not rule out a stationary laboratory receiver on different tracks.

## Checks

```sh
lake build Rule30.TrackVoltageEcho
python3 -m research track_voltage
python3 -m unittest discover -s tests -p test_track_voltage.py
```

The raw replay samples 632 individual cells on short headers.
The separate command tests use source arithmetic. Neither is a
full physical replay of the fixed universal tables.
