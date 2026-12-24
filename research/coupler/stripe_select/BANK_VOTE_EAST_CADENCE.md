# A word survives repeated scans and selects the next address

The [previous result](BANK_VOTE_EAST_RELAY.md) gave two consecutive
readings of a growing block. Here the **same variable word** survives
arbitrarily many readings on a single run. It then selects a new
marker and a corresponding payload. Every bit also controls when a
transfer takes place on every reading.

Start with any [finite eastern input](BANK_VOTE_EAST.md). Let P be
its first clock. Follow the same sequence of ordinary Rule 30 ticks
for every word length and every choice of data.

```text
T₀ = P
Tᵢ₊₁ = 20 Tᵢ
```

Fix n. From any sufficiently late rank r, use n + 1 consecutive
launches starting at Tᵣ. Let D be the payload depth of the last of
these launches. Depth d means physical site t − d at tick t.

## Repeated transfers

Choose the initial cells at depths D through D + 2n + 2 freely.
The clock P and the selected markers, sides and payload depths
through rank r + n stay fixed. Every one of the n + 1 self-timed
[CNOT chains](BANK_VOTE_FLOW.md) processes this entire interval.
At each launch Tᵢ of the run, the answers and the following timing
choices are ready before 3Tᵢ.

For two loads, consider the answer words starting at D. The number
of matching initial bits equals the number of matching answers on
**each** reading. The immediate versus delayed choices are equally
informative. Flipping just one initial bit flips its answer on
every reading and reverses the corresponding choice. All earlier
answers and the dates up to and including the next handoff stay
fixed. An [explicit conversion](../../../Rule30/CouplerStripeSelectBankVoteEastCadenceWord.lean)
recovers the final answer word from each earlier one and conversely,
given the strict eastern context and launch points.

## The following launch

On the last reading choose the first 2n answers W arbitrarily. A
single comparison row defines a word R for the whole experiment.
It has blank candidate cells from D through D + 2n at Tᵣ₊ₙ₊₁.
Its answers form R. Set the extra answer at index 2n opposite to
that row's answer. The [compiler](../../../Rule30/CouplerStripeSelectBankVoteEastCadenceLoad.lean)
can realize this and either value c at the terminal payload at
Tᵣ₊ₙ₊₁, using only the initial interval.

Let k be the first index where W differs from R, or 2n if equal.
The following [physical scan](../../../Rule30/CouplerStripeSelectBankVoteEastCadenceRepeat.lean)
finds the marker at D + k. It uses payload depth D + 2 + 2⌊k/2⌋.
The first Rule 30 update at this payload gives the new chain's first
answer. Full agreement alone reaches D + 2 + 2n and gives NOT c.
The comparison row is used only to describe and prove the operation.

## Why twentyfold spacing suffices

Multiplying a clock by an odd integer preserves its marker on the
original eastern input. Consequently Tᵢ has the same marker as
P × 4ⁱ. The latter bounds the scan depth even though the actual tick
is much later. The distance to a persistent eastern high bounds
each wait. A [square bound](../../../Rule30/CouplerStripeSelectBankVoteEastCadenceCost.lean)
on total delivery cost then works for every initial load.

If j is the depth-zero frame coordinate of the easternmost high,
choose b with 64(P + j + 8)² ≤ 2ᵇ. A sufficient starting rank is
4b + 14n. The [estimate](../../../Rule30/CouplerStripeSelectBankVoteEastCadenceWindow.lean)
uses 20⁴ ≥ 2 × 16⁴ and 20¹⁴ ≥ 16¹⁵.

[Main theorem](../../../Rule30/CouplerStripeSelectBankVoteEastCadenceResult.lean) ·
[Timing and prefix recovery](../../../Rule30/CouplerStripeSelectBankVoteEastCadenceFaithful.lean) ·
[Comparison with literal data](../../../Rule30/CouplerStripeSelectBankVoteEastCadenceExperiment.lean)

The observer identifies the clock subsequence. Conversions are
offline and may require long replays. The initial load already
determines k by first difference from the initial comparison row.
The proof gives arbitrary finite repetition counts with a variable
final address. It leaves open autonomous repeated rewriting of
general logical data.

## Independent replay

The [native replay](coupler_stripe_select_bank_vote_east_cadence.py)
exhausts literal initial patches directly. It samples ordinary Rule 30
rows, follows each moving pair and guard path and checks the prefix
and timing changes for every one-bit edit. It finds the comparison
row among the trials. No inverse compiler is used.

For input `01111110001011`, the first clock was 16384. Across all 32
five-cell patches, the first two launches had payload depths 17 and
21. The last sampled handoffs occurred by ticks 16416 and 327708.
At tick 6553600 the two-answer reference `01` gave markers 21, 22
and 23 across the eight word and terminal cases. These checks use
much earlier launches than the sufficient general bound. The
optional two-pair run tests 128 patches through tick 131072000.

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastCadenceResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_cadence
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_cadence
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_cadence --pairs 2
```
