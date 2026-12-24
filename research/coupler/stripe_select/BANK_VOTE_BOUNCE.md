# A bounded number of flags follows the same visits

The [record observer](BANK_VOTE_TRACK.md) follows a growing
sequence of actual Rule 30 gates. Its simultaneous flags are
unbounded. A passive timing shuttle can reduce that count to
**one** on the original seed and **two** uniformly over all
finite edits west of depth 14. Both bounds are sharp for the
protocol below.

There is a price. The shuttle moves two cells per tick and the
separation between the moving heads grows without bound. The
heads belong to the observer. They never write into Rule 30.

## Reflection instead of a supplied calendar

Keep the eastern clock at site t on tick t. Start a second head
at site zero and advance it one cell east on phases 2 and 4 of a
five-tick cycle starting at phase zero. Its position at tick t
is floor(2t/5).

* At the first positive clock match, create a westbound flag as
  before. Send a separate shuttle west from the clock at speed two.
* When the shuttle meets the second head, turn it east at speed two.
* At its return to the clock check the actual clock pattern again.
  A match creates another flag and sends the shuttle west again.

If the outward trip starts at P, the
[first meeting](../../../Rule30/CouplerStripeSelectBankVoteBounceMirror.lean)
is at tick 5P/4, site P/2. The return is at 2P. All relevant P
are multiples of four. The [launch proof](../../../Rule30/CouplerStripeSelectBankVoteBounceLaunch.lean)
therefore gives exactly the intended launches on every allowed
input without consulting a precomputed list.

Each flag moves west one cell per tick while its pair of raw
cells is high. The eastbound record token, contact test, ride
to the first miss and collection of the two outputs are unchanged.
The [exact reports](../../../Rule30/CouplerStripeSelectBankVoteBounceExact.lean)
hold on the unmodified high seed at every rank. The
[transition theorem](../../../Rule30/CouplerStripeSelectBankVoteBounceResult.lean)
also covers the eight initial input tests at arbitrarily deep
advancing visits through the selected receiver. It makes no
assumption of indefinite growth on those edited inputs.

## Why two flags suffice

On the unmodified seed each scan finishes before the next launch.
After a finite edit a scan can last arbitrarily long. Suppose
flags launched at S and R, with S < R, both survive to T.
The [overlap argument](../../../Rule30/CouplerStripeSelectBankVoteBounceOverlap.lean)
gives T − R ≤ R − S.

Indeed, if both flags survived longer, both launch frames would
have the original high word with a blank western prefix through
depth 2(R − S). From the first launch, the westernmost high
propagates to exactly that depth in R − S ticks. This contradicts
the blank cell required at the second launch.

Since R ≥ 2S, the earlier flag has reached at least twice its
launch date and the later flag has yet to reach twice its own.
Three active flags would place their middle member on both
sides of this divide. The [uniform bound](../../../Rule30/CouplerStripeSelectBankVoteBounceSpace.lean)
follows even for overlapping scans.

The [sharpness proof](../../../Rule30/CouplerStripeSelectBankVoteBounceSharp.lean)
constructs a finite initial patch for any chosen interval of
launches. It makes the first flag survive through every later
birth in that interval. The [construction](../../../Rule30/CouplerStripeSelectBankVoteBounceFill.lean)
uses left permutivity to set any desired finite word at a future
time, one initial bit at a time. This is preparation of a single
initial configuration.

## Why speed matters at the clock

A finite-state observer riding the clock cannot emit exactly these
launches, even after an arbitrary warmup and even if it can inspect
the entire eastern half-line plus any fixed distance to the west.
The [proof](../../../Rule30/CouplerStripeSelectBankVoteBounceEdge.lean)
uses two sufficiently late launch dates P < Q at which both
observer state and visible suffix coincide. All subsequent outputs
must agree at equal delays. A launch at 2P forces another at Q + P,
strictly between Q and 2Q.

The [cone theorem](../../../Rule30/CouplerStripeSelectBankVoteBounceCone.lean)
extends this to a distributed finite-alphabet observer with an
initially periodic eastern tail. At the clock's speed, messages
moving at most one cell east per tick can only reach it from
sites at or east of the clock. These states have a finite
description because the periodic tail remains periodic. The
theorem specifies the allowed raw lookback and the uniform
transition beyond a finite eastern strip.

This limitation concerns exact thinning **at the eastern clock**.
It leaves open recognition farther inside the field. The
[original record observer](BANK_VOTE_TRACK.md) already accepts
the intended visits at an interior contact. Neither observer
establishes a universal encoding or supplies a physical feedback
wire for Rule 30.

## Replay

The [native replay](coupler_stripe_select_bank_vote_bounce.py)
checks every raw clock match, steps the moving heads by collisions,
samples the pairs and reads both outputs. It compares the results
against the full record observer. Through tick 1048576 the shuttle
turns at ticks 163840, 327680 and 655360. The four selected payload
depths are 17, 19, 21 and 23. All eight input cases agree.

The optional longer run solves a 262144-cell initial patch by
temporal columns. A separate forward replay tests every pair from
tick 131072 up to the next birth. At tick 262144 two flags are
present at sites 0 and 262144.

```sh
lake build Rule30.CouplerStripeSelectBankVoteBounceResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_bounce
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_bounce --through 1048576 --trials
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_bounce --overlap
```
