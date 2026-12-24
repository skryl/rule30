# A growing block of answers crosses each launch

The earlier [address decision](BANK_VOTE_EAST_ROUTE.md) required
delivery of both operands that select a new payload. Here the
previous transmission continues beyond those operands. At every
selected launch on one trajectory, a whole block of computed
answers is already present in the history of the sites the new
scan is about to use.

Each new chain reads the same sites in order. **For any given
block length, the old and new answer words determine one another
exactly**, given the strict eastern context and the launch points.
The final two bits control consecutive timing choices after the
restart. Both the overlap length and the depth of those choices
can grow without bound.

## Which physical events are related

Use a [finite eastern input](BANK_VOTE_EAST.md). Take a source at
time S with payload depth D. Check the same candidate times as in
the address decision, namely 4S, 20S, 36S, ... . A candidate has
a new payload at depth D′ = 2k + 1. Test two conditions.

1. D′ exceeds D.
2. The earlier [CNOT chain](BANK_VOTE_FLOW.md) has already reached
   depth D′ + w(k) + 1 before the candidate tick.

Here w is any fixed nondecreasing function of k. Use the first
passing candidate. With w(k) = 0 this waits for two overlapping
answers. With w(k) = k it gives a growing overlap of k + 2 answers.

Every candidate on the blank-west input has the same strictly
deeper marker. The earlier chain eventually finishes the required
block. The [path proof](../../../Rule30/CouplerStripeSelectBankVoteEastRelayPath.lean)
therefore supplies a unique unbounded succession of launches. In
the growing case the overlap from launch i to launch i + 1 contains
at least i + 11 answers, counting from launch zero.

## The representation

Let A be the earlier chain's answers beginning at depth D′ and B
be the new chain's answers from its start. At a given depth the two
answers may occur many ticks apart. For the requested overlap they
occur strictly before and after the selected launch, respectively.
Even the two subsequent timing choices finish before the next
selected launch on the original trajectory.

For two initial rows agreeing strictly east of depth D′, their
A words agree for n bits exactly when their B words do. Both
conditions are equivalent to agreement of the initial rows on
those n sites. Indeed, once the strict east is fixed, each bit
moves along its line by XOR with a determined mask, and all the
transfer dates up through that bit are fixed. Applying this one
site at a time proves the [prefix equivalence](../../../Rule30/CouplerStripeSelectBankVoteEastRelayStream.lean).

The [finite conversions](../../../Rule30/CouplerStripeSelectBankVoteEastRelayTranslate.lean)
decode either word from the other by filling in an initial interval
and replaying the corresponding chain. They are inverses for every
binary word and use only the corresponding prefix in either
direction. These are offline decoding algorithms. The automaton
carries out the updates directly. There is no claim of a bounded
local converter between the two readings.

## Two choices after the restart

At the last two overlapping sites write X, Y for the old answers
and U, V for the new ones. For suitable signs a, b₀ and b₁,

```text
U = X XOR a
V = Y XOR bₓ
```

The first answer chooses whether the following transfer waits.
The second answer chooses the next such delay. Two literal initial
cells realize all four earlier answer pairs and all four combinations
of immediate versus delayed transfers. The earlier selected
addresses, the launch at D′, the preceding overlap pairs and all
handoff dates through each of the tested pairs stay fixed.
[Trial proof](../../../Rule30/CouplerStripeSelectBankVoteEastRelayTrial.lean)

The timing choice does not set a fixed delay when a wait occurs.
The signs can change with the launch and position. Varying these
cells may affect which later events exist. The growing overlap on
the original trajectory gives a sequence of pairwise transfers.
It does not establish that an arbitrary initialized tape is kept
through an unbounded sequence of logical rewrites.

## Independent replay

With input `01111` the native run found depths 17 → 27 → 33. The
overlaps had 15 and 18 answers. The second block gave the following
last pair and immediate-transfer flags in four initial rows.

| Earlier pair | New pair | Immediate flags |
|---|---|---|
| 00 | 10 | yes, no |
| 01 | 11 | yes, yes |
| 10 | 01 | no, yes |
| 11 | 00 | no, no |

The [replay](coupler_stripe_select_bank_vote_east_relay.py)
computed both conversions from independently sampled transfer
traces. The two recovered initial intervals agreed exactly with
one another and the initial load. The finite example does not
establish a uniform lookup table for all later launches.

[Main theorem](../../../Rule30/CouplerStripeSelectBankVoteEastRelayResult.lean) ·
[Conversion inverses](../../../Rule30/CouplerStripeSelectBankVoteEastRelayInverse.lean) ·
[Timing order](../../../Rule30/CouplerStripeSelectBankVoteEastRelayTime.lean)

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastRelayResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_relay --through 2097152 --trials
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_relay
```
