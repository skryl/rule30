# Changing the next address keeps every earlier choice

The [transfer comparison](BANK_VOTE_EAST_BRIDGE.md) tested alternative
answers at a common launch. Here a different choice of clock returns
gives a stronger test. All eight variations of the deciding gate's
inputs run through **the same earlier selected launches**. They
preserve the addresses, marker sides, dates and answers consumed by
every earlier decision. The next selected address depends on these
new inputs.

## Passive selection

Start from any [finite eastern word](BANK_VOTE_EAST.md) and the first
eastern clock return. Depth D means physical site t − D at tick t.
After a selected launch at time S and payload depth D, consider the
following family of possible next launches.

```text
4S, 20S, 36S, 52S, ...
```

At each, find the actual marker and the corresponding payload depth
D′. Take the **first** launch satisfying the following conditions.

- D′ is strictly greater than D.
- The running [CNOT chain](BANK_VOTE_FLOW.md) from D has already
  delivered both operands at D′ − 2 and D′ − 1 before the launch.

This is a passive timing rule. It uses timing and address information
outside the automaton. No command or intervention occurs at those
times. The selection changes from the earlier frontier test. In
particular the family discards some launches even when both answers
have arrived.

For the unedited western half-line, four times S always advances
the slot. Every candidate in the family has this same marker, so
both handoffs eventually arrive early enough. The
[recurrence proof](../../../Rule30/CouplerStripeSelectBankVoteEastRouteFamily.lean)
gives an unbounded sequence for each eastern input.

## The test at any step

Let T and D′ describe the actual next selection and let A and B be
the answers delivered to depths D′ − 2 and D′ − 1. At any step, use
just the three initial cells at these two depths and D′ to realize
every combination of A, B and the old target Z at T. The same two
signs p, q work in all eight cases.

```text
enable = (A XOR p) OR (B XOR q)
at depth D′ on tick T + 1 write Z XOR enable
```

When enabled, the next selected launch still occurs at T and uses
D′. Its first answer is exactly the write on that one tick. Otherwise
the next selected launch occurs at T or later and uses a strictly
deeper slot. Both branches start a fresh CNOT chain.

The proof keeps the selection history through S and the current
chain's answers before A. It also keeps every delivery date through
B. Thus these alternative rows test the deciding physical operation
after an arbitrarily long common history. The
[history theorem](../../../Rule30/CouplerStripeSelectBankVoteEastRouteArchive.lean)
allows arbitrary initial data at and beyond the latest payload.
Changing that payload alone reverses the current first answer.

## Why an address cannot be selected prematurely

At 4S all sites strictly east of the two deciding cells have returned
to their initial contents. Every edit of the pair or anything deeper
retains that return. Two doublings yield a period of 16S through
**both** sites. The physical OR therefore agrees at every candidate
in the family for the edited row. When low, it stays low throughout
this choice.
[Period proof](../../../Rule30/CouplerStripeSelectBankVoteEastRouteLock.lean)

The strict east stays clear of shallower markers. An edited row
needs at least as many deliveries, and both original operand dates
are unchanged. No earlier candidate can win. Even when the original
pair is skipped, a deeper marker at T repeats in the same family
at arbitrarily late times by a finite suffix period. Hence the
altered selection still occurs.
[Retry proof](../../../Rule30/CouplerStripeSelectBankVoteEastRouteRetry.lean)

## Independent check

For input `01111` the native run selected payload depths 17, 27,
33 at ticks 131072, 524288, 2097152. The two consumed words were
`0111111011` and `100000`. On the last decision, all eight trials
kept the first ten answers and their dates as well as the next four
answers. Pair 11 selected depth 35 and the three other pairs selected
depth 33 for either target. These are finite checks of the general
[Lean result](../../../Rule30/CouplerStripeSelectBankVoteEastRouteResult.lean).

The trial guarantee extends through one new selection. Further
progress on arbitrary edited rows is open. The signs can depend on
the stage. A uniform program representation and a physical means
of singling out the selected family remain to be found.

[Replay](coupler_stripe_select_bank_vote_east_route.py)

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastRouteResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_route --through 2097152 --trials
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_route
```
