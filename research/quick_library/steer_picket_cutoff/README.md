# The Picket alarm has a computable deadline

**This particular oscillator break cannot recognize an undecidable
halting problem** from a computably prepared finite core and
periodic tails. A first `101` at site 0, if one ever occurs, must
start before an explicitly bounded tick. The same holds for the
first departure from the expected `1001` heartbeat.

This result applies to [Picket](../steer_picket/README.md) with
its exact western background and detector. It leaves Rule 30
universality open. Other installations, other patterns after the
first break, and the moving tag reader are outside this theorem.

## The deadline

At every site below 2, install zero on residue 1 modulo seven
and one elsewhere. All cells farther east are free, subject only
to an eventual periodicity condition. Let w be the first site from
which the eastern tail repeats, and let p be a positive period.
Any valid onset w ≥ 0 and period p work.

Use natural-number subtraction, truncated at zero, and integer division.

```text
levels = (w + 7p - 3) // 7
visits = 134^29 + 17955 × levels
```

If a report is possible it starts on tick `4n` for some n strictly
below this visit bound. If all those visits see site 2 high, site 0
follows `1001` forever. The number of visits grows at most linearly
in the finite description length. The fixed term is about
4.85 × 10⁶¹, so the general bound is for proving decidability and
is impractical as a simulation budget.

## Why the bound exists

1. The pure background repeats every four ticks and never reports.
   Otherwise there is a first site where the initial row differs.
   That site must lie below `w + 7p`. Any later difference would
   repeat an earlier one, since shifting by seven full eastern periods
   preserves both the eastern tail and the background.
2. For a first difference at sites 2 through 8, the displacement
   bound in [Rim](../steer_picket_rim/README.md) keeps a
   difference somewhere through site 205 forever. The profile for
   those seven starting sites gives this bound directly. Every visit
   therefore spends an exception from [Vault](../steer_picket_vault/README.md)
   with k = 29. Fewer than `134^29` can precede a first report.
3. If the initial difference is still farther east, a report requires
   an earlier low at the next station, seven cells farther along.
   Shifting to that station reduces the initial distance by seven.
   Each intervening gap costs at most 17,955 additional visits.

[Distance](../../../Rule30/QuickLibrarySteerPicketCutoffDistance.lean)
proves the induction on distance. [Periodic](../../../Rule30/QuickLibrarySteerPicketCutoffPeriodic.lean)
proves the finite bound and the all-time heartbeat in the absence
of a report.

## What Lean checks

[Decision](../../../Rule30/QuickLibrarySteerPicketCutoffDecision.lean) defines
an explicit Boolean scanner on finite descriptions. It reads a
finite light cone, runs the packed local rule, and checks the pin at
site 2 every four ticks. `Description.exact` proves that it returns
true exactly when a `101` occurs at site 0 at some ordinary tick.
`transfer` states the corresponding equivalence for any proposed
encoding of a target predicate.

[Clock](../../../Rule30/QuickLibrarySteerPicketCutoffClock.lean) verifies that
any departure from the heartbeat is equivalent to a report. It also
covers a known finite setup time after which the same western
installation is present. A single fixed initial disagreement in a
common prefix already gives a uniform finite deadline for all
continuations, even without periodicity on the right.

The computability consequence uses the usual external fact that
the source halting problem is undecidable. If a computable encoder
turned that predicate into exactly this alarm, composing it with
the proved total scanner would decide the source predicate.
The proof of source undecidability is not included here.

## Is long transmission still possible?

[Wave](../steer_picket_wave/README.md) crosses thirteen gaps.
Whether every finite distance can be crossed remains open. Even if
all distances work, extending this receiver alone cannot evade the
deadline. Increasing the distance also increases the input length
that determines the bound.

```sh
lake build Rule30.QuickLibrarySteerPicketCutoffClock
```
