# The eight-rule source and a stationary oscillator on one row

One Rule 30 row now supports **both** a continuously cycling stationary
register and every command of the [padded eight-rule source](../../track/uniform/README.md).
They share an actual orbit, including arbitrarily late commands. The
register runs its own pattern independently of the payload. It is not
a physical halt detector. Universality remains open.

## Installation

The [cycling register](../../../Rule30/TrackChimeCycleApex.lean) uses the same
repeating command 4 as the [Courier terminal](../courier/README.md).
Its western control is fixed. At sites 0 through 37 place label 4
or label 10 with zero padding. Starting at site 38 place the original
literal input, delimiter and program from Uniform on a zero eastern
tail. No input-specific preparation of the western control is needed.

Every 17,036 ticks the register advances. Starting from 4 it runs
4, 1, 5, 15 forever. Starting from 10 it runs 10, 13, 2, 14, 3.
A difference between consecutive returns always occurs among the
first five cells. Either starting point works on every input.

## Why the clock survives

The [general lemma](../../../Rule30/TrackChimeCycle.lean) only needs an interval R,
a return of the negative half-line after R ticks and a change somewhere
in the first R cells at every pair of consecutive R boundaries.

For any proposed moving period p ≥ 2R, choose s in 1 through R so
p + s is a register boundary. A return on the moving rays from
−p − 2R eastward would copy the observation at p + s from time s,
p sites farther west. The next observation at p + s + R would be
copied from time s + R in the same way. Both copies are equal because
the western control returned after R ticks. This contradicts the register
change. A finite search therefore finds a differing ray for every
required power of two. The ordinary Queue clock can use those rays.

The [board construction](../../../Rule30/TrackChimeCycleBoard.lean) accepts any
such register with a literal eastern header starting at d ≤ R, as long
as the panel period is at least 2R. Command i uses a ray strictly west
of −u whenever 3i ≥ d + u. The taps eventually reach arbitrarily far
into the initial western control.

## What the external reader does

The [reader](../../../Rule30/TrackChimeCycleRead.lean) still computes tap
addresses and command dates. At rank j + 1, the raw tap may start
high on this nonblank background. It alternates every 2^(j+1)
panel periods. The reader adds 70 such intervals if the initial
tap is low and 105 if it is high. This preserves phase modulo 35
and makes each selected raw bit equal the command head.

[All dates and sites](../../../Rule30/TrackChimeCycleRoute.lean) increase strictly.
All dates are on the 2²¹ grid. A hypothetical westbound transmission
taking 35 × 2²¹ ticks per site preserves order and phase. There is no
one-tick startup correction here. The [three-high theorem](../../../Rule30/TrackChimeCycleDetect.lean)
proves that the resulting externally selected highs contain consecutive
phases 26, 23, 26 iff the compiled two-counter input halts.

The oscillator does not perform that selection, send the highs or
change on halt. A physical channel remains necessary.

```sh
lake build Rule30.TrackChimeCycleDetect
```
