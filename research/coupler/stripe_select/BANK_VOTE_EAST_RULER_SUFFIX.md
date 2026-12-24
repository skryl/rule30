# The selected scan retains every unconsumed digit

The [consecutive readings](BANK_VOTE_EAST_RULER_BLOCK.md) use
their first mismatch to choose a marker Mₖ. What happens to the
digits after k? **The selected scan itself uses all of them as
timing controls.** In its own code they determine the next
strictly deeper marker selection. This holds at every rank, even
when consecutive markers select the same payload.

## Following a selection

Fix a level k. Number the visits to its marker from t = 0. These
visits occur at block numbers m with m + 1 = 2ᵏ(2t + 1). Across
these visits the first k + 1 digits of each earlier reading are
fixed. All higher digits still take every finite word, repeatedly.

At the chosen scan let D be its payload depth. For each higher
marker M look at transfer number M + 1 − D of its actual CNOT
chain. The first transfer has number zero. The guard of this
transfer is the cell at depth M. A low guard permits an immediate
handoff. A high guard delays the operation. These choices read
the remaining digits in increasing order.

- When M ≥ D, the chain has already produced an answer at M. The
  transfer following the handoff from M tests that line.
- Two markers may share one payload. The next marker is then at
  D − 1. Its digit controls **the first transfer** out of the new
  payload, so it is still available.

For width n, the same timing bound as in the consecutive readings
covers every remaining digit through index n − 1. At each position
the earlier readings finish before the selection. The selected
control is used before the following H clock. The later readings
finish before the next deeper selection.
[Order proof](../../../Rule30/CouplerStripeSelectBankVoteEastRulerSuffixOrder.lean)

## What the timing word does

Write C(t,i) for the immediate flag of the test at Mₖ₊₁₊ᵢ.
Translating by 2ⁱ visits to level k preserves the relative test date
and flips the guard. Consequently every w-bit control word occurs
once in every 2ʷ consecutive visits. Matching prefix lengths are
preserved between the unconsumed digits before the selection,
the timing code on the selected chain and all readings at any
fixed later offset in blocks.

The first strictly deeper marker occurs **2ᵏ blocks after this
selection**. Every intervening block ends at a shallower marker.
For each i take the fixed reference bit Rᵢ = NOT C(2ⁱ − 1,i).
Let d be the first mismatch of C(t,·) and R. The next deeper
marker is M at index k + 1 + d. At every tested position through this mismatch
the actual candidate bit equals C(t,i) XOR Rᵢ. The selected
one-tick write starts another chain.

[Main theorem](../../../Rule30/CouplerStripeSelectBankVoteEastRulerSuffixResult.lean) ·
[First guard](../../../Rule30/CouplerStripeSelectBankVoteEastRulerSuffixGuard.lean) ·
[Reversal](../../../Rule30/CouplerStripeSelectBankVoteEastRulerSuffixFlip.lean) ·
[Next selection](../../../Rule30/CouplerStripeSelectBankVoteEastRulerSuffixNextRead.lean)

This establishes a repeated branch and return for data generated
by the counter. The order of selection is still the ruler function
of the block number. Period and observation positions are specified
externally. An arbitrary program's read, rewrite and future control
have yet to be encoded.

## Independent replay

On input `01111110001011`, H = 16384 and 32 clocks per block, the
[replay](coupler_stripe_select_bank_vote_east_ruler_suffix.py)
checked 32 blocks at width four. It compared the measured delays
against 68 individual physical guard samples. It also verified
prefix equivalence at every intervening phase and every block
offset through the next higher selection.

| Selected level | Payload depth | Transfer numbers | Control reference | Distinct control words | Deeper markers seen |
|---|---|---|---|---|---|
| 0 | 29 | 0, 3, 5 | 101 | 8 | 28, 31, 33, 35, 38 |
| 1 | 29 | 3, 5 | 10 | 4 | 31, 33, 35, 38 |
| 2 | 33 | 1 | 1 | 2 | 33, 35, 38 |

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastRulerSuffixResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_suffix
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_ruler_suffix
```
