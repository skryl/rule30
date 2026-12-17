# A live Queue tap eventually moves beyond every fixed receiver

Import `Rule30.WatchHeadCanalEastResult`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East`.

The bound applies to **any periodic left tail**, every positive
`Fast.Clock` period and every actual Queue program. The right
exterior may be arbitrary. There are two consequences.

* On one fixed installation, a literal live head can visit a bounded
  region only finitely often. A bounded lag also permits only finitely
  many responses to edits of the active head or the rays above it.
* Across different installations, suppose every positive input has
  some genuine marked command whose live head could reach a fixed
  receiver by one third of the elapsed time after the command,
  plus a computable input-dependent allowance. Then there is a finite
  search for the source mark using just the input, the encoding
  geometry and that allowance. The clock need never be computed.

This excludes a proposed strategy for universal detection. It leaves
open a longer westward transmission, an earlier physical computation,
a different Queue representation and an alarm allowed anywhere.

## The geometric bound

Let b be the first site of the finite patch and L the spatial period
on its left. Let p be the rightmost difference between the initial row
and its frame after N ticks. Then

```
p ≥ b − L − 2N.
```

Otherwise the cones from p and p + L lie entirely within the periodic
tail. A discrepancy at p forces one at p + L, contradicting the
definition of p. This proof uses no temporal return of the exterior.

At command k put j = 3k. Write P for the clock period, E for the
initial launch age, u for the number of elapsed strobes, and v for
the current tape. At this launch,

```
E + u = 2^j (body(v) + 1)
N     = P · 2^(j+1)
X     = tap(j+1) + P · u
X     ≥ b − L − P · E + P · 2^j (body(v) − 3).
```

The inequality uses the geometric bound on the rightmost discrepancy
at the tap. Every nonempty tape has body at least 4. A leading 1
requires at least 6. In terms of elapsed ordinary ticks t = P · u
this gives the following lower bounds.

| Tape | Bound on X |
| --- | --- |
| Nonempty | b − L + (t − 4PE) / 5 |
| Leading 1 | b − L + (3t − 4PE) / 7 |

If a change confined to sites at or above X can affect any site at
or below r after d ticks, then X ≤ r + d by the light cone. The
same lower bounds, less r, apply to the required lag. At a sufficiently
late marked command with an empty appendant, the effect cannot reach
the fixed receiver even during the entire deletion.

For a generated marked head at command k, with k at least the
original tape length, the placement must satisfy

```
max(0, r + L + d − b) ≥ 2 · 8^k.
```

A family that moves its start farther west as the input grows can
support more visits. This is how a long finite strip can satisfy the
bound. The estimate does not limit an unrelated prepared copy.

## Conditional finite search

Let D be the extra allowance, and R = max(0, r + L + D − b).
Suppose a marked live tap is in causal range by lag D + floor(t/3).
Combining the marked bound with t + PE ≥ 7P · 2^j gives
2^j ≤ 2R + E. Thus it suffices to check the original source
through command

```
floor(log2(2R + E) / 3).
```

The location bound uses no assumption that the receiver actually
reads the head. `reduction` asks for this necessary proximity on some
marked command of every positive input. `bounded` applies the same
conclusion when a physical change can affect the receiver. No negative
input condition on the receiver is needed for this implication.
Computability of the encoding start and allowance is required to
use the result as a decision procedure.

Run `python -m research watch_head_canal_east 10000`. The defaults use the
full [Echo](../dock_echo/README.md) strip with n = 0,
rightmost receiver site 14 and no extra allowance. The cutoff is
command 10. The first positive command there is 5. The Python test
checks this geometry and the speed bounds. The inequalities for
all inputs are kernel proofs.

## Lean entry points

* `Tail.front`, `Tail.balance`, `Tail.speed` and `Tail.one` give the
  rightmost discrepancy, launch and elapsed time estimates.
* `Far.same`, `Tail.future`, `escape`, `noRenewal` and `markedDeletion`
  cover fixed detectors, any physical response and full deletion.
* `scale` and `generated` bound the required western extent.
  `threshold`, `reduction` and `bounded` give the finite search.
