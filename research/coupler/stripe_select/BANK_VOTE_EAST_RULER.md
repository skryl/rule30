# One orbit produces every word and acts on the first mismatch

On a **single unedited Rule 30 trajectory**, every n-bit word occurs
as a block of physical answers, once in every 2ⁿ consecutive rounds.
An equally informative code consists of immediate versus delayed
transfers. Each code predicts the actual next marker by comparison
with its own fixed reference. Every matched prefix lets the scan
reach farther.

The [previous selector](BANK_VOTE_EAST_INDEX.md) compiled a different
initial row for each requested word. Here the same input supplies
all the words, in an order determined by a counter.

## Where to look

Start with any [finite eastern input](BANK_VOTE_EAST.md). Choose a
clock Q where the payload at twice Q is deeper than at Q. This is
possible with the starting payload beyond any prescribed depth.
Select a sufficiently large odd multiple H of Q for the desired
width. Number rounds m from zero.

| Tick | Event |
|---|---|
| (2m + 1)H | The source scan uses the same payload depth D every round. |
| Before (2m + 2)H | Its chain delivers all n answers and the following timing decisions. |
| (2m + 2)H | The receiver scan chooses the first marker. Its one-tick write becomes the new chain's first answer. |

Depth d means physical site t − d at tick t. Let Mᵢ be the marker
depth at tick 2ⁱ⁺¹H. These depths increase strictly. Changing the odd
multiplier does not change them. In each source chain take the
answers at M₀ through Mₙ₋₁, **including the intervening transfers in
the evolution**. At each chosen site also read whether the transfer
after its next handoff is immediate. This gives two n-bit words.

The [spacing bound](../../../Rule30/CouplerStripeSelectBankVoteEastRulerWindow.lean)
works for every round. For easternmost high j and D = 2s + 1, it
suffices to have H ≥ s + 5 + (j + 2s + Mₙ − D + 5)². H can depend
on n. The input and the list of sites do not.

## Why every word occurs

For either code write F(m,i) for bit i in round m. The
[half-period law](../../../Rule30/CouplerStripeSelectBankVoteEastRulerToggle.lean)
is exact.

```text
F(m + 2ⁱ, i) = NOT F(m, i)
```

At the time shift between these rounds, the entire moving frame
strictly east of Mᵢ returns to its initial state and the bit at Mᵢ
reverses. Its later evolution adds the same XOR masks in the two
rounds. This preserves the reversal. All intervening earlier
answers and wait lengths agree, and the relative handoff dates
through the following site agree. The answer and its subsequent
timing choice both reverse.

The lower i bits already repeat after 2ⁱ rounds. Thus each choice
for the lower i bits occurs with both choices of the next bit.
[Uniqueness](../../../Rule30/CouplerStripeSelectBankVoteEastRulerUnique.lean)
holds on every consecutive interval of length 2ⁿ. This is a binary
counter in a reversible code. The two words encode the same round.

## How the word selects a read

For either code, define the reference bit Rᵢ as the complement of
F(2ⁱ − 1,i). The first mismatch of the infinite word with R is
exactly k, the exponent of 2 dividing m + 1. The
[receiver](../../../Rule30/CouplerStripeSelectBankVoteEastRulerDecision.lean)
has marker depth Mₖ. For every i up to and including k the
[actual bit](../../../Rule30/CouplerStripeSelectBankVoteEastRulerGate.lean)
at Mᵢ on the receiver tick equals F(m,i) XOR Rᵢ. These are
fixed signs, shared across every round. The incoming high is one
of the two neighboring cells used by Rule 30 for the selected write.

If k < n the supplied word identifies the exact marker. Full
agreement of all n bits means the marker is deeper than all n
positions. Even with H fixed, full matches reach an unbounded set
of payload depths. Consecutive marker depths can share a payload
when they address opposite sides of the same pair.

[Main theorem](../../../Rule30/CouplerStripeSelectBankVoteEastRulerResult.lean) ·
[Chronology](../../../Rule30/CouplerStripeSelectBankVoteEastRulerTrace.lean) ·
[Reference formula](../../../Rule30/CouplerStripeSelectBankVoteEastRulerReference.lean)

The observer selects the H clocks and the sparse positions. Nothing
is written from outside after initialization. The regular order of
these reads follows the ruler function of the round number. It
remains open how to let arbitrary program data alter this sequence
and retain an unbounded logical memory.

## Independent replay

With the fixed input `01111110001011` and H = 16384, D = 17,
the five observed marker depths were 18, 20, 23, 24, 27. The
references were `01101` and `11101`. The first rounds illustrate
both codes and the two distinct marker sides at payload depth 25.

| Round | Answers | Immediate flags | Marker | Payload |
|---|---|---|---|---|
| 0 | 11110 | 01101 | 18 | 19 |
| 1 | 00110 | 10100 | 20 | 21 |
| 2 | 10110 | 00110 | 18 | 19 |
| 3 | 01001 | 11011 | 23 | 25 |
| 7 | 01110 | 11110 | 24 | 25 |
| 31 | 01101 | 11101 | 28 | 29 |

The [native replay](coupler_stripe_select_bank_vote_east_ruler.py)
also checked 1024 rounds through tick 33554432 at width nine. It
saw all 512 answer words and all 512 timing words twice. These
are finite checks of the independently proved recurrence.

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastRulerResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler --width 9
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_ruler
```
