# An exact limit on the stationary meter supply

[Alto](../alto/README.md) can carry a moving universal interpreter and a
stationary meter on a single Rule 30 orbit. The meter reads a sequence
of pulse times prepared in advance. Can we encode that schedule using a
finite patch on a periodic background?

For this particular control language, **no**. The obstruction applies
to every complete compiled run, including a program entering its
forty-command halt cycle immediately.

## A finite local hypothesis

[BrassTile](../../../Rule30/CopperBrassTile.lean) tests the same finite region at
every return `524288 n`. Sites −524288 through −1 must contain the idle
or pulse block for that round, and sites 0 through 10 must carry an
allowed phase word. All other cells are unrestricted. The hypothesis
specifies legal local controls. It assumes no infinite supply.

The left-permutive inverse shows that such a tile and the western row
at the next return determine the whole preceding west. Iteration gives
[`characterization`](../../../Rule30/CopperBrassPrefix.lean). Any ordinary orbit
with these local controls must have exactly the west used by Alto. Two
eastern continuations with the same west cannot choose different pulse
streams by staying in this language.

## Why a periodic west fails

Suppose the initial west becomes periodic after `a` cells, with period
`p`. The completely idle reference has a periodic exterior with some
fixed parameters `b,q`. A block of `d` idle rounds starting at round
`n` followed by a genuine pulse forces

```
524288 d + 2 < max(a + 524288 n, b) + p q.
```

This [bound](../../../Rule30/CopperBrassBound.lean) already holds through the
first round after the idle block. A longer shared interval would contain
a full common period inside both periodic exteriors and force agreement
at the site that must encode the next pulse.

[The high-head schedule](../../../Rule30/CopperBrassGaps.lean) has its j-th pulse
at round at least `8^j`. Therefore it contains idle stretches with
`d − n` arbitrarily large. The bound cannot hold. Even an arbitrary
startup delay and spatial translation of an ordinary finite-patch
encoding cannot fix it, by [`no_tail`](../../../Rule30/CopperBrassPrice.lean).

The obstruction concerns the prescribed blocks and timing. A different
local presentation, a different timing convention or an independent
sensor could escape it.

## What finite patches do attain

For every finite number of input rounds, [BrassEncoding](../../../Rule30/CopperBrassEncoding.lean)
computes a periodic western exterior and finite patch for that pulse
prefix followed by idle forever. The right tail is blank. The western
period may depend on the prefix.

[BrassResult](../../../Rule30/CopperBrassResult.lean) proves that the physical
interpreter on this same orbit continues to execute every command,
including those after the last supplied pulse. The stationary listener
stays on forever. It reports precisely the authentic cycle completions
covered by the prefix and stays silent afterward, with no false positives.

For each halting program some finite prefix suffices. The theorem
quantifies over the chosen prefix and supplies no adequate bound
computable from the program and input. It cannot by itself establish
universality.

Build with `lake build Rule30.CopperBrassResult`.
