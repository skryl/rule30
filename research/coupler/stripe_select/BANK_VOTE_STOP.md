# An exact alarm for a reader that stops advancing

On every [allowed western input](BANK_VOTE_OFFSET.md), one
passive observer can recognize whether the far reader will
**ever run out of new marker depths**. It requires no supplied
depth bound or final tick.

* If the depths are bounded, the alarm fires at a finite time.
  Left running, it fires arbitrarily late at the deepest marker.
* If the depths are unbounded, it never fires.

This is an exact signal for a property of this memory system.
To turn it into a halt detector for a universal machine one
would need an effective encoding with bounded reads exactly
on the halting cases, together with a simulation invariant.
The alarm does not establish such an encoding.

[Exact alarm](../../../Rule30/CouplerStripeRiseStopResult.lean) ·
[Contact test](../../../Rule30/CouplerStripeRiseStopSignal.lean) ·
[Replay](coupler_stripe_rise_stop.py) ·
[Tests](../../../tests/python/coupler/test_coupler_stripe_rise_stop.py)

## What the observer sees

Use the [existing record observer](BANK_VOTE_TRACK.md). The
initial row is the 32-bit seed with any finite changes at depths
15 and greater. A depth D denotes physical site t − D at tick t.
The marker is the nearest high at positive depth on a far clock.
The scan writes a bit one or two cells beyond the marker.

At each positive far-clock match a flag starts at site t. It
moves west one cell per tick while its pair is high and disappears
at the first miss. A record token starts at depth 14. It travels
east until an incoming flag certifies a deeper marker. Then it
follows that flag west to the first miss, reverses, and carries
one bit a telling which side of the pair held the marker.

At tick t, suppose the waiting token is at i. Look for a flag
at site w = i − a. Read the two Rule 30 cells at w and w + 1.

| Orientation a | Ride toward a deeper marker | Report a tie | Ignore |
| --- | --- | --- | --- |
| 0 | 11 | 01 | 00 or 10 |
| 1 | 11 or 01 | 00 or 10 | None |

The alarm fires on a **tie**, including orientation. Two
different markers can write to the same slot. That alone never
raises the alarm. The [waiting rule](../../../Rule30/CouplerStripeRiseStopWait.lean)
applies only after a record has been reached. While riding, the
token follows its own flag.

The observer is external. It uses raw cells, a moving clock, the
record token and a layer of flags with at most one at each site.
The number of simultaneous flags has no fixed bound. Nothing is
written to the automaton. The [shuttle](BANK_VOTE_BOUNCE.md)
selects only certain clocks and cannot simply replace the flag
layer here. A [serial comparison](BANK_VOTE_PAIR.md) now detects
the same property with one probe at a time, using later clocks.

## Why a tie proves a global bound

Call the original seed's marker depth at clock 2ᵐ its rank-m
depth Dₘ. These depths strictly increase. Take any two clocks on
one edited row with difference 2ᵐ times an odd number. The
[comparison theorem](../../../Rule30/CouplerStripeRiseStopGap.lean)
gives two cases.

* Different markers imply that the shallower depth is Dₘ.
* Equal markers imply that their depth is less than Dₘ.

The proof compares the first of the two clock frames with the
original seed. Their nearest disagreement stays on its moving
ray for the entire interval. This comparison is used in the
proof alone.

Suppose a marker of depth d repeats and that some visit, at
any time, goes deeper. Comparing d with that deeper marker
gives d = Dₙ for some rank n. The two equal markers have
d < Dₘ, hence n < m. Exactly 2ⁿ clocks after the first visit
there must then be a deeper marker, strictly **between** the
two equal ones. This contradicts the token still waiting there.
See [the intervening visit](../../../Rule30/CouplerStripeRiseStopRepeat.lean).

Conversely, a bounded sequence of integer depths has a deepest
marker. The [token reaches it](../../../Rule30/CouplerStripeRiseStopChase.lean)
by following first strict contacts. No subsequent flag can
take it deeper. Every visited marker returns arbitrarily late,
so another flag eventually raises the alarm.

## Independent physical checks

The native replay searches all ticks through 16 far launches
for the raw clock signature, then follows the two-cell contacts.
A separate packed simulation computes the nearest marker from
the launch row and compares the complete list of record changes
and ties. The finite replay checks six autonomous inputs.

| Extra initial highs by depth | Record depths through clock 16 | First alarm tick |
| --- | --- | --- |
| None | 15, 18, 19, 22, 23 | Never, by the theorem |
| 15 | 16 | 393,224 |
| 17 | 15, 17 | 524,297 |
| 18 | 15, 21 | 1,310,731 |
| 18 and 19 | 15, 19, 21 | 1,835,019 |
| 20 | 15, 18, 19, 20 | 2,097,162 |

The two rows with an edit at depth 18 illustrate
why a fixed doubling calendar misses relevant observations.
For the double edit, clock 6 reaches 21 and clock 14 reports it
again. Neither is a power of two.

```sh
lake build Rule30.CouplerStripeRiseStopResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_rise_stop --count 16
python3 -m unittest tests.python.coupler.test_coupler_stripe_rise_stop
```
