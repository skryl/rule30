# Every intervening scan carries the same variable word

The [recurring counter](BANK_VOTE_EAST_RULER.md) reads a different
word on each round and selects the next marker by first difference.
Here **arbitrarily many consecutive scans at multiple payload depths
read the same logical word** before that selection. Every scan
gives its own reversible encoding, both in physical answers and in
immediate versus delayed transfers. All words occur indefinitely
on one unedited trajectory.

## Blocks of consecutive clocks

Use any [finite eastern input](BANK_VOTE_EAST.md). Follow clocks at
ticks H, 2H, 3H, ... . Select a power of two L. Group the clocks in
blocks of L. Both H and L are constant throughout an experiment.

```text
Clock number         Lm + 1      Lm + 2      ...      Lm + L − 1     L(m + 1)
Event                reading     reading     ...      reading        selection
```

At every one of the first L − 1 positions in a block the scan's
payload and side are the same as at that position in block zero.
These positions need not agree with one another. Taking L large
enough gives arbitrarily many distinct starting payloads, because
the [addresses advance](../../../Rule30/CouplerStripeSelectBankVoteEastRulerBlockPlaces.lean)
at least every two doublings. Choose L so the scan at LH advances
past the one at LH/2.

For i starting at zero let Mᵢ be the marker depth at 2ⁱLH. For
width n, take each reading's answers at depths M₀ through Mₙ₋₁.
The chain starts shallower than or at M₀ and acts on every site
in between. All chosen answers and the following timing decisions
are ready **before the very next H clock**.

## What survives

Take two blocks. At any reading, count the matching leading bits of
the two answer words. This number is identical for every other
reading and for the timing words. It is even preserved if the other
two readings are taken a common number of blocks later. Equivalently
each new digit is its old value XOR a sign determined by the earlier
digits for a fixed pair of readings. This follows from the
[half-period reversals](../../../Rule30/CouplerStripeSelectBankVoteEastRulerBlockToggle.lean)
and [prefix theorem](../../../Rule30/CouplerStripeSelectBankVoteEastRulerBlockTransform.lean).

At each reading, all 2ⁿ answer words and all 2ⁿ timing words occur
once each in every 2ⁿ consecutive blocks. Each reading has its own
reference for each code. The first mismatch in **any** reading
identifies the same final marker Mₖ, where k is the exponent of 2
in m + 1. A complete match means k ≥ n and includes unbounded
payload depths. At each tested position through the mismatch,
the actual final marker candidate is a fixed-sign copy of the
corresponding answer and timing bit at every reading.

These are relations on the one physical history. The proof does
not store a table of signs in the row. An observer chooses H, L
and the sparse positions. The regular order of the counter still
determines which addresses are selected. The result leaves open
programmable updates to this order.

## Scope and evidence

[Main theorem](../../../Rule30/CouplerStripeSelectBankVoteEastRulerBlockResult.lean) ·
[Timing](../../../Rule30/CouplerStripeSelectBankVoteEastRulerBlockCost.lean) ·
[Reading and final gate](../../../Rule30/CouplerStripeSelectBankVoteEastRulerBlockReading.lean)

For every binary input, arbitrarily large L work. With such an L
fixed, H may be chosen for each desired width n as an odd multiple
of the first clock. This preserves all the marker depths. With j
the easternmost high and s the slot number for Mₙ, it suffices that
H ≥ s + 5 + (j + Mₙ + 4)².

The [native replay](coupler_stripe_select_bank_vote_east_ruler_block.py)
used input `01111110001011`, H = 16384 and L = 32. In 1024
consecutive scans through tick 16777216, each of 32 blocks
had 31 readings using payload depths 17, 19, 21 and 25. All
readings sampled the same four sites at depths 27, 28, 31 and 33.
Each reading produced all 16 words twice. Here are five examples.

| Position | Payload | Answer reference | Timing reference | First four answer words |
|---|---|---|---|---|
| 1 | 17 | 1000 | 0000 | 0011, 1110, 0110, 1010 |
| 2 | 19 | 0100 | 1100 | 1100, 0011, 1001, 0110 |
| 4 | 21 | 1111 | 0111 | 0011, 1001, 0110, 1101 |
| 8 | 25 | 1100 | 0100 | 0011, 1001, 0110, 1111 |
| 16 | 25 | 1101 | 1111 | 0110, 1011, 0010, 1111 |

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastRulerBlockResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_block
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_ruler_block
```
