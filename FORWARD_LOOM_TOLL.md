# Toll

The [Sieve](FORWARD_LOOM_SIEVE.md) program now has a single
incoming ray, transfer time, transfer site and alarm date at
each raw length. All pairs of independent fields of length
`3^d−1` and both flag values are allowed.

Different pairs give **different** candidate dates on that ray.
On every positive the candidate is the true first marked command
after d full generated division passes. Even taking equal masks
u = v gives at least `2^(3^d−1)` such arrival dates at the same
length. All reach the same cell at the same later tick. All give
the first `00100` at sites 0 through 4 and the first 101-tick
failure at site zero on the same respective dates.

The candidate date still enters the preparation of the initial
row. The physical compensation below removes the date variation
from the receiver and report, leaving the earlier rendezvous
dependent on the raw launch. The comparison of copied masks
and the genuine Queue contact are both necessary. The construction
remains specific to this program and family.

## Why the dates agree

For the Queue period P and the reference rank R from Sieve, let
e be the raw launch with the final flag forced to E. The actual
candidate tick is `t = P(R−e)`. Varying the input bits changes e
even when both fields have the same populations as before.

Two Weave routes start and end in the zero phase. Their widths
agree exactly and their durations differ by 64, a power of two.

| Choice | Route | Width | Ordinary ticks |
| --- | --- | ---: | ---: |
| 0 | 14 M, 55 N, E | 89,217 | 68,798 |
| 1 | 69 E | 89,217 | 68,862 |

Here M, N and E are the Weave weigh, turn and erase blocks.
For each raw bit a lay out `1111aa`, with the weight of each
successive bit multiplied by eight. Place a single one ahead of
this sequence and repeat the whole sequence P/64 times. The
result has N positions depending only on the input length and
exactly `Pe/64` ones. The constructor just copies literals.
Counting the longer transits is a proof about the orbit.

An incoming bit s takes `4666+34s` ticks in a leading triple and
erase. The first departure on the far ray is therefore at

    t + 4666 + 68798N + Pe + 34s = PR + 4666 + 68798N + 34s.

Write H for the right-hand side at s = 0. The far ray at H
is low for zero and still high for one. The same idle pair up to
this tick restores the receiver. On the ordinary Rule 30 orbit
the contact is copied to `spot d` at tick `clock d = H`.
The selected ray is always `ray d`. The receiver's remaining
duration is the same as in Sieve. With A = `date d`, the first
marker is at `Elm.date A−40` and the first period failure at
`Elm.date A−18`. The station needs only the local clock or the
five-bit word.

## What the orbit distinguishes

At contact the entire eastern half in the moving frame is identical
across all masks with the same flag. In particular every E tape
presents the same unique marked parse. On mismatched populations
it occurs outside every actual command. Both the clock and the
instantaneous marker remain silent forever on those inputs.

For each positive, flipping the real generated cell at its own
arrival erases the moving mark, flips the later transfer cell
and prevents both reports forever. Flipping the later cell alone
also prevents both reports. For equal populations and the low
flag, either one-site intervention creates a report. For unequal
populations the orbit rejects either flag and either edit. Every
intervention is a separate counterfactual.

Import `Rule30.ForwardLoomTollResult` and open
`Rule30.ForwardLoom.Toll`. See `works`, `unique`, `same`,
`generated`, `genuine`, `rejected`, `enabled`, `geometry`,
`simulation` and `initialized`. The proof uses the full moving
Queue clock. Only the stationary detector or period comparison
is required to observe the result. The finite patches are very
large and these general results are formal, without replaying
the full cones numerically.
