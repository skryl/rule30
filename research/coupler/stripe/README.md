# A sharp inverse bound from an alternating background

Take a stationary alternating row. In one ordinary Rule 30 orbit
the first disagreement with this row can move four sites east on
every tick forever. This is **erasure**. The changing boundary
overtakes preexisting differences. Signals still travel at most
one site per tick.

## The two words

Let site `a` be a zero of the alternating row, with every site to
its west unchanged. At `a` require one of two ten-bit words, with
the first site in the low bit. [Lean checks](../../../Rule30/CouplerStripeGate.lean)
all possibilities for the two still-free bits at the right of
a one-step preimage.

| Word at a now | Possible words at a−4 one tick earlier |
|---|---|
| `0x171` | `0xf1` |
| `0xf1` | `0xf1`, `0x171` |

Every predecessor has the matching alternating west through
`a−5`. The pair of words is closed under going backward.

For any `n`, [Launch](../../../Rule30/CouplerStripeLaunch.lean) constructs
a patch of width `3n+15` between identical alternating backgrounds.
At every tick `t ≤ n`, the first disagreement is `a+4t`
and the ten-bit test succeeds there. At the next tick the word
is `0x2d1` and the test fails. The duration is prepared at
initialization. [Replay](coupler_stripe.py) independently checks
the first disagreement and every word on the full light cone.

[Limit](../../../Rule30/CouplerStripeLimit.lean) obtains one infinite orbit
by compactness. Its eastern tail cannot be eventually periodic.
If an initial tail has spatial period `p>0` beginning at site `b`,
a successful test at `a+4t` forces `a+3t < b+2p`. Otherwise
the disagreement would have an identical copy two periods west.

## Implication for inverse waiting

Suppose a reference row agrees with an alternating tail starting
at `a+m`, with a zero at that site. Observing the row after `t`
ticks on the following interval recovers the original sites from
`a` through `a+m`, endpoints included.

```text
[a+t, a+t+m+3t+1)
```

[Sync](../../../Rule30/CouplerStripeSync.lean) proves the implication for
arbitrary competing rows. [Cover](../../../Rule30/CouplerStripeCover.lean)
uses the moving disagreement to show that deleting the last
observed bit makes it false for every `m,t`.

This restricts proposed proofs of indefinite waiting by finding
a predecessor in the same family for every allowed row. Suppose
the family includes every eastern continuation of one fixed
western half-row.

* If all rows share one fixed bit, such a predecessor scheme is
  impossible even with arbitrary positive return times.
* If all rows exclude some fixed finite pattern at one location,
  the same conclusion holds for a common positive return time.

A return proof for a fixed station must therefore constrain
arbitrarily remote eastern data or use a different invariant.
This obstruction leaves [infinite Cell reload](../drive_graph/README.md)
open.
