# Any subset of an unbounded array can signal site zero

Start with an arbitrary finite vector of independent bits. **Site zero
reports exactly when at least one bit is high.** The same Rule 30 row
contains the [eight-rule Latch](../../double_relay_bobbin_track/latch/README.md)
with fixed payload `010`. It reaches the terminal cycle exactly in
the reporting cases. Every subset is allowed, with no primary or retry
designation.

This is a family of halt predictions. Each bit has a pair of physical
contacts and a separate repeated block in the literal input. The two
encodings account for the same answer. [Lean proves](../../../Rule30/TrackChimeFanInAlarm.lean)
the stationary deadline precedes every scheduled moving read. A
general halt event generated during execution remains open.

## What the station sees

The [Rally](../rally/README.md) plates begin at site 23. For input
bit i, counting from zero, set site 101 + 548i to that bit and site
461 + 548i to its complement. All other plate cells stay fixed. The
western tail is 137-periodic and the eastern tail is blank.

At tick four the first high contact launches a westbound marker one
site to its left. With no high contact, the guard at the far end moves
east forever and site zero keeps its exact 137-tick rhythm. On every
tick t, the station checks for 1 at t and zeros at t + 1 and t + 11,
all in the same column.

The [initialization proof](../../../Rule30/TrackChimeFanInEncoding.lean) shows
every initial cell depends on at most one input bit. With two or more
bits, any chosen initial site has the same value on some pair of inputs
with opposite answers. The [delay proof](../../../Rule30/TrackChimeFanInDelay.lean)
compares all zeros with a single one in the last position. Their entire
histories agree wherever site plus tick is less than the final pin index.
This gives arbitrarily long indistinguishable histories at a fixed site.

## How the table computes the same OR

Choose powers of four B ≥ 548n + 561 and R > 3n, where n is the input
length. The least such choices require [at most quadratic space](../../../Rule30/TrackChimeFanInCapacity.lean).
The row begins its literal encoding at 15 with `10000001`, the plates
and the guard. Each block of the remaining input contributes its bit
to the Latch by repeating it B times at every fourth position. All
field offsets and padding widths depend only on n, B and R.

Let k be the number of high bits. It is used here to describe the
result of the computation. The encoder never has to count high bits.

1. The first two sweeps select positions 2, 6, 10 and so on. They
   prepend a zero and emit `0` for zero and `0100` for one. The
   balanced contacts give the same prefix length on every input.
2. Each repeated block now occupies B cells for zero or 4B for one.
   Its ones all miss the next [sampling stride](../../../Rule30/TrackChimeFanInSpread.lean).
   That moves a fixed trailing one by 3B places per active block.
3. After log₂ B halvings the [whole word](../../../Rule30/TrackChimeFanInSentinel.lean)
   has length 5R + 3k. Its sole one sits at zero-based position
   2R + 3k.
4. If k is zero, further selections reach the perpetual two-cycle
   `00100 → 010 → 00100`. Otherwise, start with d = 3k. While d
   is even, halving divides R and d together by two. Since 0 < d < R
   and R is a power of two, d eventually becomes odd first. The one
   then occupies an odd index and vanishes at the next halving.
   [The remaining zeros converge to a singleton](../../../Rule30/TrackChimeFanInParity.lean).

The exact [stationary and external observations](../../../Rule30/TrackChimeFanInAlarm.lean)
are proved equivalent on this input family. The physical station uses
only the contact section. The later length calculation uses the repeated
blocks. A connection from a late tag event to the receiver would require
a further construction.

## Replay

```sh
lake build Rule30.TrackChimeFanInDelay
make orbit_fast
python -m research track_chime_fan_in
python -m unittest discover -s tests -p test_track_chime_fan_in.py
```

The tests replay all 16 four-bit cases using 1,306,397 literal input
digits each. The following first completions are raw measurements.

| Bits | Reduced length | Sole one | First report |
| --- | ---: | ---: | ---: |
| 0000 | 80 | 32 | Never |
| 1000 | 83 | 35 | 344 |
| 0011 | 86 | 38 | 4,070 |
| 0001 | 83 | 35 | 5,947 |
| 1111 | 92 | 44 | 344 |
