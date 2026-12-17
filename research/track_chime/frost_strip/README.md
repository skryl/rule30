# A uniform startup from a binary patch

The [pin loader](../frost_pin/README.md) allowed any payload on a
fixed number of pins. Here the initial auxiliary state is **identical
at every site, for every input length and every input value**. A
finite binary patch on a blank background carries the entire input,
including its framing. One time-independent nearest-neighbor rule
handles both startup and the rest of the computation.

For the [fixed five-rule table](../../penta/overview/README.md), watch the auxiliary alarm
at zero on every tick. It goes high exactly on halting instances in
the sense of eventual detection. Every halting instance gives another
high after any prescribed finite cutoff. No halting-time bound,
per-input observation schedule or extra initial circuitry is supplied.

This is still a larger-alphabet product cellular automaton. The raw
binary component obeys Rule 30 on every tick. The alarm, counters,
startup logic and traveling messages belong to the auxiliary part.
A fixed alarm in the binary projection alone remains open.

## The first seventeen ticks

Each site builds its radius-17 window of the original input by
copying neighboring samples. The only adjacent ones in each 32-site
block are its first two bits. The next nine payload bits are
interleaved with zeros. A site can see markers 17 cells to its left
and 15 cells to its right. Together they distinguish the launch
point, ordinary posts, the final post and the exterior. The leftmost
marker is at 15, so the launch point is at zero.

In parallel every site keeps the last seventeen values of its
ordinary Rule 30 bit. On tick 17 the decoder initializes the circuit
and on subsequent ticks the writers use the actual delayed samples.
The rule discards the binary field of each auxiliary update. There
is no independent second binary orbit. The raw row never pauses.

## What fills the startup posts

Let K denote the unpadded clock exponent and p the number of tag
rules. Choose a power of two B between 8 and 16 times (K + p + 8).
The frame has B blocks and the startup chain spans S = 16B pairs of
sites. Pad the input on the left with the smallest multiple of p
strictly greater than 2S zeros. Popping these zeros restores the
original tag phase and tape exactly. The new clock exponent H equals
K plus the number of padding zeros. All raw highs now fit before H.

One post per block processes the paired wires. The rightmost post
begins with a constant high at trial S. Write S = 2^m.

1. Select the first pulse in each group of 2^m. This produces the
   positive multiples of S.
2. Select the last pulse in each group of 2^(H−m). The two wires
   now carry exactly the positive multiples of 2^H.
3. Keep the first wire unchanged. Filter the second by the octal
   digits of the padded tape, with 5 for a low bit and 3 for a high
   bit. The two outputs match the
   [original startup](../frost_grid/README.md) on every positive
   trial. The zero trial has a fixed initial value.

Runs of up to 80 identical binary selections or 80 octal zero
digits fit in a single command, using two counters of 240 bits
each. The framing proof checks that all commands fit and the raw
patch length grows linearly with the original tape length at fixed
table. The timestamps can be extremely large. This is a proof of
finite local implementation, with no claim of practical speed.

## Lean checks

* [Padding](../../../Rule30/TrackChimeFrostStripPadding.lean) proves that
  padding preserves halting and bounds the frame length.
* [Filter](../../../Rule30/TrackChimeFrostStripFilter.lean),
  [Run](../../../Rule30/TrackChimeFrostStripRun.lean),
  [Program](../../../Rule30/TrackChimeFrostStripProgram.lean) and
  [Stream](../../../Rule30/TrackChimeFrostStripStream.lean) prove the
  finite command logic, capacity and exact timing.
* [Codec](../../../Rule30/TrackChimeFrostStripCodec.lean) and
  [Rule](../../../Rule30/TrackChimeFrostStripRule.lean) check framing,
  the radius-17 local decoder and the radius-one circuit.
* [Rails](../../../Rule30/TrackChimeFrostStripRails.lean) and
  [Agree](../../../Rule30/TrackChimeFrostStripAgree.lean) verify every
  writer, message and alarm against the preloaded circuit.
* [Warm](../../../Rule30/TrackChimeFrostStripWarm.lean) and
  [Site](../../../Rule30/TrackChimeFrostStripSite.lean) prove the window
  collection, delay, finite alphabet, uniform initialization
  and exact Rule 30 projection.
* [Result](../../../Rule30/TrackChimeFrostStripResult.lean) proves
  `Strip.reads`, `Strip.reports`, `Strip.universal` and
  `Strip.skipped` for the single radius-one product rule.
