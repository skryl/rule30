# What can still trigger the Posting alarm?

[Posting](../posting/README.md) couples a real earlier write to an
autonomous fixed detector. A later marked head appears on the very same
ordinary Rule 30 orbit. The later head is **causally dispensable** to
this detector, even when every live data tap at its launch is included.

## Fixed physical boundary

At the release of a [Balance](../balance/README.md) board let
`p = Scale.pin w` and `B = p + 591`. Keep the release row and allow
arbitrary changes at **every subsequent tick** on all sites `x ≥ B`.
Require the ordinary Rule 30 update for every site `x < B`, including
the one immediately adjacent to the altered half-line. The cut is
stationary.

* `Barrier.Safe.outcome` preserves the all-time detector equivalence
  `score w s ≠ k` for the actual input bit `s`.
* Below threshold, `Safe.early` preserves the crossing at
  `Scale.whenHit w s`. Above threshold, `Locked.report` preserves the
  unique tick `Scale.stop w k + 1224`. Equality gives silence forever.

The first 34-cell pulse arrives at ray `p − 957` by tick 725.
Every subsequent block has width `L` and delay `D` satisfying
`D ≤ L` and `2D − L ≤ 789`. The rightmost site needed to renew the
pulse is at most `p − 957 + 725 + 33 + 789 = p + 590`. The proof checks
each renewal and the untouched moving boundary below it. This recovers
the transition across the final corridor and the permanent western
lock. A single light cone traced back from the eventual report would
give a much wider bound.

## The first marked launch

Take any Posting input with first marked command `i`. Let `v` be its
actual live tape of length `L`, `c` the installed Queue clock, `P` its
period, `t` the posting strobe and `u` the tick of this marked launch.
The last live data address is `q = 3(i + L − 1) + 1`.

1. `Posting.ahead` gives `t + 2P 2^q + 3738 ≤ u`. The tape starts
   with a one. Even if every later digit is zero, the leading one and
   the nonzero last digit give enough slack for this inequality.
2. `Posting.reserved` puts `u` within the original length reserve.
   For `N = P 2^q` in this reserve, `Barrier.location` gives
   `p ≤ c.tap q + t + 2N + 3147`. Otherwise a cold prefix of width
   at most `2N + 2190` would retain its idle pair under a dyadic
   shift by `N` ticks, impossible for the 34-phase sequence.
3. Therefore `B ≤ c.tap q + u`. By monotonicity every data tap
   `c.tap (3(i + j) + 1) + u` for `0 ≤ j < L` is also exterior.
   This includes the marked head. The complete Queue parser checks
   additional cells beyond these data taps.

## Interventions

These are causal tests. The actual Posting computation uses a single
unmodified orbit throughout.

* On every positive input, flip only the marked head tap at tick `u`.
  All complete parses with a high head fail at that moment, at every
  address. Ordinary evolution from the changed row still rings.
  See `Posting.contrast` and `vetoSingle`.
* Flip only the earlier release pin at tick `t`. At each subsequent
  tick restore the entire exterior from the original orbit. Every live
  data tap at the original first mark is restored, yet the detector
  still follows the earlier intervention. See `correctedBand`,
  `correctedTap` and `sustained`. This repeated restoration does not
  assert a complete parse.
* On sensitive positive inputs, make the same earlier pin flip and
  evolve ordinarily until tick `u`. At this tick alone replace a
  finite exterior interval with a reference band. The complete parser
  accepts the original marked command with tape `v` shortened by two
  final cells. The remaining prefix starts with a one because `L` is
  at least four. The installed reader's `Clock.Mark` is true and
  ordinary evolution from this edited row stays silent forever.
  `Posting.disconnected` proves both directions of the contrast,
  including the opposite outcome after the single marked-head veto.
  The copied band is a diagnostic intervention. It supplies no evidence
  of a legal earlier Queue history for the shortened tape.

A later-launch trigger will need another coupling to this half-line
or another receiver geometry. The restriction applies to the supplied
installation.
Universality remains open.

## Checks

`Rule30.ForwardLoomBarrierReader` imports the proofs. The direct replay

```
python -m research forward_loom_barrier 1 0 1
```

overwrites the eastern boundary every tick. It reports the boundary
26488, cutoff 81248 and a single hit at 82472. The unit tests also
check the marked launch inequalities on 26 positive tapes using
ordinary cyclic tag steps. The all-time quantifiers are proved in Lean.
