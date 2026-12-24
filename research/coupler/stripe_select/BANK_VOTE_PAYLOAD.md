# A physical write can become the next marker

There are arbitrarily deep locations where a [far write](BANK_VOTE_RISE.md)
does three jobs. Its answer can select a new write, become the next
marker, and cause an exact [record tie](BANK_VOTE_STOP.md) at that
marker. The next write has its own independent target bit.

[Lean result](../../../Rule30/CouplerStripeRisePayloadResult.lean) ·
[Replay](coupler_stripe_rise_payload.py) ·
[Tests](../../../tests/python/coupler/test_coupler_stripe_rise_payload.py)

## From a write to a report

Start with the 32-bit seed `0xde2d3d3b`, low bit at site zero.
Depth d means physical site t − d at tick t. Let Dₘ be the seed's
marker depth at P = 131,072 × 2ᵐ. The data address for this marker is

```text
d = Dₘ + 1 + (Dₘ mod 2).
```

Choose a rank where **Dₘ < d < Dₘ₊₁**. This places the address in
a gap in the seed's marker sequence. Change any finite block of
initial cells starting at d and extending west. The original marker
at P survives.

1. The scan launched at P writes a complement A at d. It also
   launches a chain of XORs with first answer B at d + 1.
2. At 2P the bit X at d is A XOR a fixed polarity. That polarity
   is the A obtained on the original seed. All shallower depths
   below the origin are blank.
3. If X is high, the next marker is d. Its scan complements a fresh
   target Z at d + 2. The first record tie occurs at tick
   **4P + ⌈d/2⌉** at marker d, and repeats every 2P ticks.
4. If X is low, no clock ever visits d as a marker. A different
   marker can still cause a tie, even at the same time. The
   [port](../../../Rule30/CouplerStripeRisePayloadPort.lean) checks
   both position and orientation. Two adjacent depths can have
   the same flight time.

All eight combinations of A, B and Z can be obtained by setting the
three initial cells at depths d through d + 2. On the original seed
there is no tie anywhere. An important limitation is that
[X also equals the initial bit at d](../../../Rule30/CouplerStripeRisePayloadReply.lean).
Here the report reads a transported input. We still need a mechanism
that makes the report depend on termination of a simulated program.

## Why the supply of such addresses is unbounded

The [gap theorem](BANK_VOTE_LIMIT.md) alone might skip only cells
that never serve as data addresses. To exclude this, consider a
sequence of markers advancing exactly two cells at each step.

At coordinate i = −Dₘ the seed column complements after P ticks.
Its eastern neighbor y at i + 1 has period P and varies in time.
In the moving frame the update is

```text
xᵢ(t+1) = xᵢ(t) XOR (xᵢ₊₁(t) OR xᵢ₊₂(t)).
```

Every column west of zero has some high bit in time. A high
immediately east forces a flip. This also shows that y changes.
Define Δf(t) = f(t+1) XOR f(t). For a power of two P,
Δᴾf(t) = f(t+P) XOR f(t). Applying this to the update for the
western neighbor z at i − 1 gives

```text
Δᴾ⁺¹ z = NOT y.
```

If a difference of y of positive order N is nonzero, the
[difference of z of order P + 1 + N](../../../Rule30/CouplerStripeRisePayloadLift.lean)
is also nonzero. A two-cell advance makes z the next eastern
neighbor with period 2P. The distance from the difference order to
the period has decreased by one, from P − N to P − N − 1.
That distance must stay positive because the difference at the
period vanishes. Starting at N = 1, a run of two-cell advances
[has to end](../../../Rule30/CouplerStripeRisePayloadBreak.lean).

If data addresses eventually never lay in gaps, an even marker
could advance only one cell and an odd marker at most two.
Two successive one-cell advances are impossible. Thus no late odd
marker could advance to an even one, and all sufficiently late
advances would have to be exactly two. This contradicts the bound
above. The [address theorem](../../../Rule30/CouplerStripeRisePayloadSlots.lean)
also gives a finite upper bound on the next qualifying rank.

## Independent checks

An AVX-512 replay tested all eight triples at each of two ranks.
Both examples have polarity zero. Dates below are for the high X cases.

| Rank | P | Seed markers | Data address | First report tick |
| --- | --- | --- | --- | --- |
| 0 | 131,072 | 15 → 18 | 17 | 524,297 |
| 2 | 524,288 | 19 → 22 | 21 | 2,097,163 |

```sh
lake build Rule30.CouplerStripeRisePayloadResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_rise_payload --rank 2
python3 -m unittest tests.python.coupler.test_coupler_stripe_rise_payload
```
