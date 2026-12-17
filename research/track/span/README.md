# One head tap and the span of a moving clock

[Reader](../../../Rule30/TrackSpanAction.lean) · [Walk](../../../Rule30/TrackSpanPath.lean) · [Two-counter corollaries](../../../Rule30/TrackSpanCounter.lean) · [False positives](../../../Rule30/TrackSpanAlias.lean)

**Externally timed simulation.** For either fixed eight-rule
[Track](../../double_relay_bobbin_track/overview/README.md) compiler, a finite patch on blank
tails suffices for an exact moving observer. It uses

* the lowest and highest set-bit positions of a normalized edge distance,
* one calibrated Rule 30 cell, and
* a literal, fixed header.

The observer keeps no decoded tape, saved length or command counter
between visits. It still selects the visits. The distance encodes the
entire tape and an observer given its full numerical value could do the
arithmetic itself. This does **not** establish Rule 30 universality.

## Reading the span

Start with `1`, the flattened eight appendants, and `1` on a blank line.
Let S be the clock period of this header. Work in coordinates moving
right one site per tick. At strobe a (physical time S·a), the first
one is at −2S·a and the header is restored. The reader needs
the leftmost one. The first one found by scanning left from the header
would in general be wrong. A finite support bound follows from the
initial patch and the light cone.

For tape v at raw command j, write B for bijective binary, least
significant digit first, with digits 1 for low and 2 for high. The
launch age is

```
a = 2^j (2 B(v) + 5).
```

The [encoding](../../../Rule30/TrackSpanEncoding.lean) takes the interval from
the left edge through the final header one at the initial tape's age.
This takes a finite, generally enormous Rule 30 preparation. No
predicted stopping time is used. From this point the row evolves
without interventions.

The low set-bit index of a gives j. Every nonempty reachable tape
ends in zero, even between complete sweeps. For a nonempty tape the
high set-bit index m is j + length(v) + 1. For an empty tape it is
j + 2. Thus only the lone zero and empty tape have the same small span.

Use the rightmost difference between strobe 0 and strobe 2^(j+1)
as a tap. Compare its current value against the fixed calibration
at strobe 5·2^j. Agreement means high or empty. This follows from
the tap's exact alternation and B(v)'s parity. Both its coordinate
and calibration are independent of the variable input. Computing
them still depends on the unbounded index j.

| Reading | Next action in strobes |
|---|---|
| Different | Wait 3·2^j |
| Equal and m = j + 2 | Stop |
| Equal and larger span | Wait 2^j + 2^m B(appendant[j mod 8]) |

These waits are positive on all live steps. The appendant can be
read from the header with a fixed layout. Arithmetic on the two
indices alone does not choose the branch. The two one-bit inputs
already give the same indices and opposite tap readings.

## Why the clock still matters

`Span.path` proves every prefix of the walk, in both directions.
`Span.fixed` and `Span.twin` give exact two-counter halting
equivalences. The schedule is essential. At ages 5·2^j, every
initialization eventually passes the empty comparison, even for
a source which runs forever.

More strongly, all larger ages of the very same orbit will occur
in these moving coordinates. Every initialization passes, arbitrarily
late, through the initial row of some sufficiently long all-zero
source word. That word halts. Its entire future occurs from there too.
Consequently, for any Track payload admitting a nonhalting word,
no predicate of the moving row tested at all ticks can characterize
halting for all Track words with this encoding (`Span.impossible`).
The statement includes arbitrarily large windows and predicates of
the full future determined by the row. It does not apply to fixed
laboratory sites, to observers that remember the start, or to other
encodings. It uses the all-zero family, without assuming those are
valid compiler outputs.

## Reproduction

```sh
lake build Rule30.TrackSpanAlias
python3 -m research track_span 00100 00100
python3 -m unittest discover -s tests -p test_track_span.py
```

The symbolic test compares age arithmetic with direct queue
execution. The physical test independently replays 320 probes
for five short headers, four ranks and all tapes through length four
ending low or empty. These are checks on the tap and the edge.
The full eight-rule headers are too large for those replays.
