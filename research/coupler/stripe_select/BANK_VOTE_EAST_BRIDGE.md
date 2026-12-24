# A transfer chain selects the next scan

On every [finite eastern input](BANK_VOTE_EAST.md), there is a
deterministic infinite sequence of operations with increasing
depth. The last address decision at every step uses **two answers
already delivered by the preceding computation**. Its one-tick
gate output is the value at the start of the following chain.

The observer can identify this sequence without a supplied list
of dates or addresses. Its comparison interval can grow. All
gates and transfers occur on the unmodified Rule 30 trajectory.

## Which launches count

Use the first eastern clock return as the initial launch. As in
the [scan](BANK_VOTE_EAST.md), depth D denotes physical site t − D
at tick t. A launch reads a slot at an odd depth D, then starts
a [chain of CNOTs](BANK_VOTE_FLOW.md). Call its answers A₀, A₁,
A₂, ... in order of delivery at depths D, D + 1, D + 2, ... .
Every answer has a finite date. One guard cursor suffices to
follow these deliveries. It moves one physical cell east when
the eastern neighbor is high and stays in place otherwise.

After the first answer, at each clock return T use the cursor
depth F at T − 1. Take the **first** return satisfying both tests.

1. Depths 1 through D − 1 are blank at T.
2. Some depth from D through F − 1 is high at T.

The nearest high is at D + n. Excluding F ensures both answers
at the final pair, including a possible neighbor just west of
this high, arrived strictly before T. No positions past the
cursor need to be inspected, including on rejected attempts.

The [frontier proof](../../../Rule30/CouplerStripeSelectBankVoteEastBridgeTest.lean)
identifies this test with a condition on the actual handoff dates.
The [existence proof](../../../Rule30/CouplerStripeSelectBankVoteEastBridgeReach.lean)
uses the launch time S of the current scan. At 4S the slot is
strictly deeper, and all positive odd multiples of 4S reproduce
that marker. Eventually the cursor has passed it. The next scan
uses depth D + 2 + 2⌊n/2⌋, so the sequence grows without bound.

## Where the control bits come from

For the proof, fix the input east of depth D. Take a comparison
row prepared at tick zero so that depths D through D + n + 1
are blank at T. Let R be its sequence of computed answers at
the same source launch. Left permutivity makes this preparation
possible. It is only used to specify the signs below.

The marker index n is the first disagreement between A and R.
Indeed, if all previous answers agree, the two initial rows
agree through the previous site. The next answer date is then
the same on both rows. At this site the difference between the
rows persists along the right-moving line for all ticks, so
agreement at delivery is equivalent to agreement at T.
[Lean proof](../../../Rule30/CouplerStripeSelectBankVoteEastBridgeCompare.lean)

For i = 0, 2, 4, ... through 2⌊n/2⌋ the raw Rule 30 update
at depth D + i + 2 obeys

```text
enableᵢ = (Aᵢ XOR Rᵢ) OR (Aᵢ₊₁ XOR Rᵢ₊₁)
new bit = old bit XOR enableᵢ
```

Only the last of these enables is high. This signed OR follows
from simultaneous two-bit equality. The second bit's polarity
on its own may depend on the first bit. The actual gate always
uses the two neighboring physical cells. Its last output is
exactly A₀ of the next scan. The [connection theorem](../../../Rule30/CouplerStripeSelectBankVoteEastBridgeResult.lean)
covers every step, plus connections of arbitrary length from
any fixed source if later eligible returns are also considered.

## Input tests

At any such connection, [three initial cells](../../../Rule30/CouplerStripeSelectBankVoteEastBridgeTrial.lean)
suffice for all eight combinations of the last two answers
and the receiver's old target. Earlier answers and all dates
through both operands stay fixed. Three operand pairs select
the target, one skips it for a deeper slot. These evaluate
the same launch T on the modified rows. Different earlier
acceptance tests or capped long-term growth are possible there.

A native replay of input `01111` gives the following examples.

| Launch | Receiver | Depths | Answers A | Reference R |
|---:|---:|---:|---|---|
| 131072 | 262144 | 17 → 23 | 011111 | 011101 |
| 262144 | 524288 | 23 → 27 | 1110 | 1101 |

The first gate at depth 23 sees the answer pair 11 with signs
01. The eight initial tests select depth 23 for pairs 00, 10
and 11, and depth 25 for 01.

## Limits

The eastern clock comparison and the growing interval test are
observer operations. The signs may change between steps. The
proof gives neither a uniform interpretation as instructions nor
a preserved logical tape. Only the selected depths are proved
unbounded for the first-return sequence. The longer comparisons
use additional later returns.

[Independent replay](coupler_stripe_select_bank_vote_east_bridge.py)

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastBridgeResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bridge --through 1048576 --trials
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_bridge
```
