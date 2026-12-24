# When can different programs keep using the far reader?

The [advancing reader](BANK_VOTE_RISE.md) reaches unboundedly many
addresses on a single finite seed. A program written to its west
faces two restrictions.

* At the selected doubling dates, **any extra high cell eventually
  fixes the address**. Changing the dates by a fixed offset allows
  exactly the corresponding forward phase of the original seed.
* Even allowing **every far clock**, two inputs that both keep
  unbounded access have exactly the same finite space-time patterns.
  No word occurring anywhere in one history can be a halt signal
  absent from the other.

These restrictions concern this controller and these initial rows.
In particular, a halting input could have bounded reads. The proof
also leaves open using a different eastern controller, following a
distinguished path from initialization or looking at a fixed physical
site.

[Main results](../../../Rule30/CouplerStripeRiseOffsetResult.lean) ·
[Alarm limit](../../../Rule30/CouplerStripeRiseOffsetBarrier.lean) ·
[Replay](coupler_stripe_rise_offset.py) ·
[Tests](../../../tests/python/coupler/test_coupler_stripe_rise_offset.py)

## The reader and its clock

Place the low bit of `0xde2d3d3b` at site 0 and the remaining
bits to the east. Unlisted sites are low. Keep this seed unchanged
through site −14 and allow any finite edit farther west. These are
the [enabled inputs](../../../Rule30/CouplerStripeSelectBankVotePivotProgram.lean).
At tick t, coordinate i in the moving frame means actual site t + i.
Depth D means i = −D.

The [far clock](../../../Rule30/CouplerStripeSelectBankVoteTrackClock.lean)
matches at exactly the positive multiples of T = 131,072. At every
such match, a physical scan reaches the nearest high strictly west
of coordinate zero, its **marker**. If its depth is 2k or 2k − 1,
the **data slot** is at depth 2k + 1. The scan complements that
bit and launches a [chain of transfers](BANK_VOTE_FLOW.md).
The proofs use these actual operations on autonomous Rule 30 rows.

## A comparison that works forever

If two inputs agree strictly east of coordinate r and differ at r,
the same is true at every tick in the moving frame. The update at r
is XOR with the OR of the next two bits to the east. The two
updates therefore apply exactly the same mask. See the
[first-difference proof](../../../Rule30/CouplerStripeRiseOffsetFirst.lean).

Write a positive clock number as 2ᵐ(2v + 1). The original seed
has the [same marker depth](../../../Rule30/CouplerStripeRiseOffsetRanks.lean)
Dₘ at every odd multiple of 2ᵐ. Dₘ increases strictly with m.
For an edited input let d be the smallest depth with an added high.
Comparison with the original at the same tick gives the following
[exact alternatives](../../../Rule30/CouplerStripeRiseOffsetCompare.lean).

| Original marker | Marker after editing |
| --- | --- |
| Dₘ < d | Dₘ |
| Dₘ > d | d |
| Dₘ = d | Strictly deeper than d |

Only one rank can take the third branch, though it may do so on
infinitely many dates. At all sufficiently high ranks the answer
is d. For any fixed number of subsequent gates, their operands,
outputs and delays also [repeat exactly](../../../Rule30/CouplerStripeRiseOffsetChain.lean)
at sufficiently high ranks. The initial segment that repeats can
grow with rank. This establishes no fixed bound on the length of a
transfer chain.

### Offsetting the dates

Choose any function v(m) of nonnegative integers, one odd multiple
per rank. For fixed a and b, sample the positive clocks s satisfying

```text
s + b = a + 2ᵐ (2 v(m) + 1).
```

The selected depths are unbounded if and only if a ≤ b and the
input is the **entire** original row advanced by (b − a)T ticks
and expressed in the moving frame. This includes the growing
western part. The proof [aligns the two rows](../../../Rule30/CouplerStripeRiseOffsetShift.lean)
and uses the same comparison. A [leftmost high](../../../Rule30/CouplerStripeRiseOffsetPhase.lean)
excludes negative advances, and a [finite initial segment](../../../Rule30/CouplerStripeRiseOffsetBound.lean)
cannot supply unbounded depth on its own.

## What if we use every clock?

Call an input wide if, for every depth, **some** far clock reaches
a deeper marker. The [all-clock criterion](../../../Rule30/CouplerStripeRiseOffsetReach.lean)
is exact. For each coordinate r there must be some forward clock
phase of the original seed agreeing with the input at every
coordinate from r eastward. Different r may use different phases.

To see why, a scan past r means the whole portion from r to −1
is clear. The eastern head has already returned. This gives a match
to the seed on that entire tail. The tail of each enabled row is
periodic because a return of an eastern block extends one cell west
in at most twice the time. Advancing to a return of the input tail
therefore gives the required phase of the seed. Conversely, each
such match evolves to a common return, giving arbitrarily late
scans past r.

## Consequence for local halt signals

Choose two wide inputs and a coordinate r. Their initial tails
from r eastward [match after a suitable shift](../../../Rule30/CouplerStripeRiseOffsetTrace.lean).
This match repeats on an infinite arithmetic progression. Every
future cell at moving coordinate at least r now agrees as well.

Take a finite rectangle starting at tick t and physical site j,
lasting h ticks. Its westernmost moving coordinate is
r = j − t − h + 1. A match from r copies the entire rectangle
after translating it equally far in space and time. The translation
is a multiple of T. The [alarm theorem](../../../Rule30/CouplerStripeRiseOffsetAlarm.lean)
therefore lets a detector use the box contents, size, moving
coordinate and tick modulo T. It can accept any collection of
such boxes. If it fires on one wide input, it fires infinitely
often on every wide input.

There is a quantitative version. Suppose a box fires on input X
and the detector stays silent on a wide input Y. Every far marker
on X then has depth **at most t − j + h − 1**, including all
visits before the firing. Even one visit beyond this bound would
give enough common tail to copy the box to Y. Thus a halt word
confined near the moving controller cannot distinguish a run
that first uses arbitrarily distant markers from a silent wide run.

This reasoning does not give a computer-independent obstruction
to universality. For example, following a unique probe from tick
zero retains information that a translated box can lose.

## Numerical checks

```sh
lake build Rule30.CouplerStripeRiseOffsetResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_rise_offset
python3 -m unittest tests.python.coupler.test_coupler_stripe_rise_offset
```

The table gives actual marker depths. Each column is one more
interval of T ticks.

| Initial row | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Original | 15 | 18 | 15 | 19 | 15 | 18 | 15 | 22 |
| Add depth 17 | 15 | 17 | 15 | 17 | 15 | 17 | 15 | 17 |
| Add depth 18 | 15 | 21 | 15 | 18 | 15 | 19 | 15 | 18 |
| Advance one clock | 18 | 15 | 19 | 15 | 18 | 15 | 22 | — |

The AVX-512 replay checked all 31 scans, including the preceding
operand and the corrected write. A separate packed evolution
checked every sampled eastern tail. For the last row the runner
rebased the full 262,176-cell light cone and compared the results
with clocks 2 through 8 on the original. The finite tests illustrate
the distinction between a rank and a date. Lean proves the unbounded
claims independently.
