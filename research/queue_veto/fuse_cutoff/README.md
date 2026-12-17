# A finite command bound for every delayed Track warning

A receiver that needs a western Flare half near the moving tape has
a [finite command deadline](../../../Rule30/QueueVetoFuseTrackVelocityCutoff.lean)
under the compiled Track hypotheses. This includes **every echo and
arbitrarily late attempts**, with no phase or head-alignment test.
It even permits an intervening region whose width grows almost as
fast as the clock.

Suppose the [ten-cell tape](../../track/voltage/README.md) appears at command j.
Measure physical tick t from the actual initial row. A contact at
rank i means the Flare half extends strictly west of
`tap(i) + t − g`, with g the signed gap to the tap. Allow an arbitrary
fixed additive allowance b, computable for each input before the run.

[Any time from that launch onward](../../../Rule30/QueueVetoFuseTrackVelocityWarning.lean)
the following cases have explicit rank bounds.

* At any i ≤ j + 1, including the raw warning, allow
  `g ≤ b + 512t/513`.
* At any i ≤ j + 10, allow `g ≤ b`.
* More generally choose an integer R from 1 through 513 with
  `R · 2ⁱ ≤ 1026 · 2ʲ`. Allow `g ≤ b + (1 − 1/R)t`.

The fixed-gap result extends to every Binary launch with tape w, at
all i ≤ j + length(w) and also i ≤ j + 1, including empty input.

## The estimate

Write P for the header period, E for the initial strobe age and A for
the start of the finite encoding. Take L and S from the
[stationary ceiling](../fuse_velocity/README.md) with this A, and
set M = L − A + S + 308.

[The rightmost changed tap](../../../Rule30/QueueVetoFuseTrackVelocityTap.lean)
after P · 2ⁱ ticks has coordinate at least A − 2P · 2ⁱ − 143. Farther
west, a difference with the initial row would also occur 143 sites to
the east, contradicting the definition of the tap. Combined with the
stationary ceiling this gives

    t − g ≤ 2P · 2ⁱ + M.

Launch on the ten-cell tape has absolute age 2053 · 2ʲ strobes.
So at and after launch the physical age satisfies

    P · 2ʲ + 2R · P · 2ⁱ ≤ t + PE.

Putting these together yields

    P · 2ʲ ≤ R · max(0, M + b) + PE.

Use R = 513 on the right for a uniform bound, divide by P and take
the integer binary logarithm. Another 30 source steps suffice for the
Track halt test. If every halt required such a contact, the resulting
finite simulation would decide the source question.

This excludes a class of physical interfaces. It leaves open a
signal travelling west across a sufficiently large intervening region,
a different medium, or a detector that does not need a Flare half.
