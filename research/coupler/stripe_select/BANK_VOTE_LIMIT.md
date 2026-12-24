# One added bit selects an arbitrarily late alarm

For any proposed time and depth bounds, there is a site farther
west where adding **one high cell** to the original seed makes the
[record alarm](BANK_VOTE_STOP.md) fire for the first time after
the proposed time. Leaving the cell low gives permanent silence.
With the high installed, changing any finite number of cells still
farther west preserves the complete schedule of reports.

There is also a classification for **every allowed western input**,
including inputs with no known first edit in a gap. The reports
are either absent or a single arithmetic progression, with no
extra reports before that progression.

[Arbitrarily late first alarm](../../../Rule30/CouplerStripeRiseLimitResult.lean) ·
[All report times](../../../Rule30/CouplerStripeRiseLimitTrain.lean) ·
[Replay](coupler_stripe_rise_limit.py) ·
[Tests](../../../tests/python/coupler/test_coupler_stripe_rise_limit.py)

## Where to put the bit

Depth D means initial site −D, then physical site t − D on tick t.
Count the far clocks in units of T = 131,072 ticks. Let Dₘ be
the marker depth on the original seed at clock 2ᵐ. Choose any
missing integer d between two consecutive depths Dₘ and Dₘ₊₁.

```text
Seed             Dₘ                 Dₘ₊₁
                  │                   │
Depth increases   └─────────●─────────┘
                            d
                    one initial high
```

The [comparison](BANK_VOTE_OFFSET.md) now clips every marker
at d. Clock numbers divisible by L = 2ᵐ⁺¹ visit d. All other
clocks have the same shallower markers as before. Since d lies
strictly between the ranks, no clock skips past it. The first
visit sets the record. Each subsequent visit causes a tie.

The [first report](../../../Rule30/CouplerStripeRiseLimitSwitch.lean)
is therefore at tick **2LT + ⌈d/2⌉**, with a further report every
LT ticks. The last term is the flight time of the flag. Nothing
in the observer uses L or a supplied waiting period.

## Why gaps never run out

A marker at moving coordinate i on a seed return of period P
has a column that complements after P ticks. If the next marker
lies exactly one cell farther west, the column at i − 1
complements after 2P.

For the next column at i − 2, compare its bits at ticks t and
t + 2P by XOR. Call the result F(t). The Rule 30 update and
the two complement relations imply

```text
F(t+1) XOR F(t) = NOT column(i, t).
```

Consequently F(t) XOR F(t + P) alternates every tick. P is even,
so the alternating value agrees at 0 and P. It follows that
F(0) = F(2P). The bit at i − 2 has returned to its original low
value at 4P. It cannot be the next marker.

Thus two consecutive one-cell advances are impossible. At least
one of the next two depths after any marker is skipped forever.
See the [column argument](../../../Rule30/CouplerStripeRiseLimitMask.lean)
and [spacing theorem](../../../Rule30/CouplerStripeRiseLimitSpacing.lean).

## What happens on other inputs?

Suppose an arbitrary allowed finite western edit gives bounded
reads, with deepest marker d. Let s be the first clock reaching d.
Let n be the least rank whose original marker is deeper than d.
The [return theorem](../../../Rule30/CouplerStripeRiseLimitPeriod.lean)
fixes the stride L = 2ⁿ. Every future occurrence of d comes at
s + vL for a positive integer v, and every such clock reaches d.
Moreover 1 ≤ s ≤ L. The [observer](../../../Rule30/CouplerStripeRiseLimitFirst.lean)
reaches d on the first occurrence and fires on each later one.
The report ticks are precisely

```text
T (s + vL) + ⌈d/2⌉       v = 1, 2, 3, ...
```

This gives an exact time law once the final record is known. It
does not decide from the input whether such a record exists.
Nor does it identify an arbitrary program's halting with bounded
reads.

## Numerical checks

An AVX-512 replay checked six rows through 16 clocks, including
the final flag flights. A separate packed evolution found seed
depths 15, 18, 19, 22 and 23. All observed report dates agreed
with the progression.

| Initial high depths | Deepest marker | First visit s | Stride L | First report tick |
| --- | --- | --- | --- | --- |
| 15 | 16 | 1 | 2 | 393,224 |
| 17 | 17 | 2 | 2 | 524,297 |
| 18 | 21 | 2 | 8 | 1,310,731 |
| 18, 19 | 21 | 6 | 8 | 1,835,019 |
| 20 | 20 | 8 | 8 | 2,097,162 |
| 20, 21, 23 | 20 | 8 | 8 | 2,097,162 |

```sh
lake build Rule30.CouplerStripeRiseLimitResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_rise_limit
python3 -m unittest tests.python.coupler.test_coupler_stripe_rise_limit
```
