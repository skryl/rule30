# A uniform time budget for the first n handoffs

Fix any number n of CNOT transfers. At every sufficiently deep
[scan](BANK_VOTE_EAST_ROUTE.md), all n transfers complete within
a common finite number of ticks after the first answer. The bound
does not depend on the eastern input length, the depth itself or
any western data at and beyond the payload. The latter can even
be an arbitrary infinite half-line.

In particular, at all sufficiently late selected steps on every
finite eastern input, these answers are ready before 3S, where
S is the selected launch tick. The first possible receiver in
that family is at 4S. This gives time to compare arbitrarily
many live answers at a single receiver.

## A supply of highs at the left boundary

There is a general fact about Rule 30 behind this bound. Let the
leftmost high start at site 0. The entire eastern half-line is
arbitrary. Use coordinates j in the left-moving frame, so that
site j at tick t is physical site j − t.

For any m ≥ 0 set

```text
p = 2^m
W(m) = m + 2p + 1
B(m) = p − 1 + 2p² + m + 2p + 1
```

**At every tick t ≥ B(m), at least one site in [m, W(m)] is high.**
The high can change position. Applying this to successive disjoint
intervals proves that, after some common time, any prescribed
number of highs occur simultaneously in a bounded left strip.
[Support theorem](../../../Rule30/CouplerStripeSelectBankVoteEastStripWidth.lean)

The argument proceeds as follows.

1. The leftmost bit stays high at coordinate 0. Each new column
   sees a periodic input from the left once its predecessors have
   settled. Sampling once per period leaves only two possibilities
   for its value. After at most one period the whole prefix
   therefore repeats with at most twice the period. Through m this
   gives period p after p − 1 ticks.
2. When the last column of a periodic prefix ever goes high, the
   next bit resets independently of its old value. The same period
   then extends another site. If the last column stays permanently
   low, a high two sites farther east becomes permanent. A high
   must reach one of each adjacent pair by the time available,
   and after that the update across the low column is an OR.
   [Reset and permanent high](../../../Rule30/CouplerStripeSelectBankVoteEastStripDark.lean)
3. Either this permanent high appears within 2p extensions, or the
   same period holds all the way through m + 2p. In the second
   case a completely blank interval from m through m + 2p is
   impossible. The last high to its west would advance 2p sites
   through zeros during the period, contradicting the return.
   [Propagation](../../../Rule30/CouplerStripeSelectBankVoteEastStripSweep.lean)

## Applying the strip to a right-moving transfer

Suppose the scan slot is k and the first answer is at depth 2k + 1.
That answer occurs k + 3 or k + 4 ticks after launch. The launch
row agrees with the blank-west input strictly east of its marker.

At a transfer at most v ticks later, choose m = 11 + 2v. In the
left-moving coordinates above, the entire strip starting at m
is still beyond the influence of that marker and all subsequent
western data. If k ≥ B(m), the strip supplies a physical high
strictly east of the current guard. The distance from guard n is
at most W(m) + n.

A high guard persisting for d ticks forces the next d − 1 sites
to its east to have started low in the right-moving frame.
Consequently the distance to the measured high bounds the wait.
[Guard proof](../../../Rule30/CouplerStripeSelectBankVoteEastStripGuard.lean)

Starting with L₀ = K₀ = 0, the proof uses

```text
m = 11 + 2Lₙ
Lₙ₊₁ = Lₙ + W(m) + n + 1
Kₙ₊₁ = Kₙ + B(m)
```

For k ≥ Kₙ, answer n arrives by Lₙ ticks after answer zero. For
k ≥ Kₙ + Lₙ, the scan's own time bound k + 11 ≤ S yields the
deadline 3S. The bounds grow extremely quickly. Their purpose is
to prove uniformity, and they give little information about
practical delays. No observer waits for them or forces a transfer.
[Uniformity proof](../../../Rule30/CouplerStripeSelectBankVoteEastStripResult.lean)

## Independent checks

A bit-parallel test checked every eastern prefix through W(m) for
m from 0 through 3, including all 1,048,576 prefixes for m = 3.
Every prefix was tested through B(m) + 32. In a separate AVX-512
replay of input `01111`, the first 32 handoffs at depths 17, 27
and 33 took 47, 51 and 50 ticks. Loading 32 initial cells at and
beyond each payload gave 49, 45 and 50 ticks. Each measured delay
was checked against a high in the independently evolved strip.

These finite cases do not reach the large uniform thresholds.
The argument proves a time budget. It leaves open which operations
a growing sequence of readers can perform with the delivered data.

[Replay](coupler_stripe_select_bank_vote_east_strip.py)

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastStripResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_strip --full --through 2097152
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_strip
```
