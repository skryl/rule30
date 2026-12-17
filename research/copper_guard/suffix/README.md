# When finite memory cannot authenticate a moving clock

[Answer at any time](../../../Rule30/CopperGuardSuffixTrack.lean) ·
[Exact terminal launch](../../../Rule30/CopperGuardSuffixResult.lean) ·
[Span reader](../../track/span/README.md)

Both fixed eight-rule Track compilers encode arbitrary two-counter
instances. With the [Queue](../../../Rule30/CompassQueueEncoding.lean) and
[Span](../../../Rule30/TrackSpanEncoding.lean) installations, all inputs to a
fixed compiler start at different ages of **one orbit in moving
coordinates**. This restricts what a finite-state observer can do.

* In either installation, no effective finite-state observer of those
  moving rows can recognize halting, even if it chooses the alarm time.
* In Span, even a **noncomputable** finite-state observer cannot produce
  its first alarm at the genuine empty launch on every halting compiled
  input. This second bound places no requirement on nonhalting runs.

These statements concern the compiled inputs themselves. They require
no uncompiled counterexamples. The proofs in Lean give reductions to
decision procedures with fixed finite advice. The contradiction uses
the external undecidability theorem described below.

## The observation model

Write `frame x t i = run x t (i+t)`. For each fixed table there are a
seed X and a computable start A(w) such that the installed row for w is
`frame X A(w)`. After t ticks the moving row is

```
frame (frame X A(w)) t = frame X (A(w) + t).
```

The [observer](../../../Rule30/CopperGuardSuffixObserver.lean) can inspect the
entire current moving row and even receives the absolute master age
T = A(w) + t. Its initial state may depend on the input. Each step may
perform arbitrary computation, retaining one of m states between ticks.
It can also issue a first alarm, latched for the analysis. An effective
step must terminate and can make any finite number of row queries, each
obtainable by ordinary finite Rule 30 simulation.

Finite windows, periodic tests, finite phase memory, finitely many saved
bits, and probes computed from T are all included. The observer gets
no continuing access to w, A(w), or the unbounded elapsed time t. A
fixed laboratory site i reads moving coordinate i − t. At common age
T that coordinate equals i + A(w) − T and need not agree across inputs.
**A stationary detector therefore escapes this argument.** So does
an encoding whose moving rows are not suffixes of finitely many fixed
orbits. The argument supplies no detector in either case.

## Alarm allowed at any time

Consider all starts and initial states on the common orbit. Two paths
that have both started and reach the same state at the same age have
identical futures. A collection of forever-quiet paths that never meet
one another has at most m members. For any finite collection, inspect
their states at a common age after the latest start.

[Cover](../../../Rule30/CopperGuardSuffixCover.lean) selects at most m quiet
representatives such that every quiet path eventually meets one. If
some quiet path were still uncovered, it could be added. The finite
list of pairs (start, state) is fixed advice for the observer, independent
of any input. No procedure for finding that list uniformly from a sensor
description is asserted.

[Certificate](../../../Rule30/CopperGuardSuffixCertificate.lean) tests both
possible outcomes. Simulate the input and the representatives through
successive master ages. Return yes on an alarm and no on a meeting
with a representative after both have started. One of these tests
eventually succeeds, and the answers cannot conflict. For an effective
observer this is an algorithm with finitely many hardcoded integers.
Existence of one such list would suffice for decidability.

The four [compiler reductions](../../../Rule30/CopperGuardSuffixTrack.lean)
are `fixedQueue`, `twinQueue`, `fixedSpan` and `twinSpan`. A rule
allowed to initialize one state with an oracle for halting is outside
this first consequence.

## Authentication at the true final launch

The stronger argument requires no algorithm for the observer itself.
In Span an apparent empty launch is tested at a strobe, using the
master age, a calibrated tap and the span. The [gate](../../../Rule30/CopperGuardSuffixAuthenticate.lean)
only needs to allow genuine visits and reject counterfeits when that
test is positive. It may act arbitrarily on all other ticks. Feeding
its permission bit to the [probe](../../../Rule30/CopperGuardSuffixStrobe.lean)
requires no extra retained states.

For a halting input, let j be its first raw empty command. The
[ticket](../../../Rule30/CopperGuardSuffixTicket.lean) for j checks that all
earlier commands are live and command j is empty. Its master date is

```
D(j) = stride × 5 × 2^j.
```

[Punctual](../../../Rule30/CopperGuardSuffixPunctual.lean) proves that the
combined monitor must first fire at D(j). This is a consequence of
true launch authentication. A filter that directly emits a first alarm
at that date also suffices.

Choose a cut u in master time. A job crosses u when it has already
started and its ticket date is at least u. Count **distinct dates**,
regardless of how many jobs share each one. There are at most m.
Two crossing jobs with different dates must still be quiet at the cut,
and equal observer states there would force the same first alarm.
[Capacity](../../../Rule30/CopperGuardSuffixStrike.lean) formalizes the bound.

The integer count has a [limsup](../../../Rule30/CopperGuardSuffixCalendar.lean)
k ≤ m. Choose a threshold a after which the count never exceeds k.
Arbitrarily late cuts attain k. These two natural numbers are all the
advice needed for a decision algorithm that **never runs the observer**.

1. For input x, enumerate cuts u at least a and at least A(x), together
   with lists of k finite jobs and raw command numbers. Enumerate
   all finite tuples fairly, for instance by increasing description size.
2. [Check](../../../Rule30/CopperGuardSuffixDeadline.lean) each tuple by finite
   source execution. All tickets must be valid, cross u, and give
   pairwise distinct dates. Some tuple passes by the definition of k,
   including the empty list when k = 0.
3. Let B be u plus the sum of those dates. A halting x with a date
   greater than B would add a new crossing date, contradicting the
   bound k. Thus if x halts then j ≤ D(j) ≤ B.
4. [Test](../../../Rule30/CopperGuardSuffixBounded.lean) the raw commands
   through B. Accept exactly when a ticket for x is found.

`binary_sensor` and `twin_sensor` in
[Result](../../../Rule30/CopperGuardSuffixResult.lean) give this reduction
for an exact first alarm. `binary_gate` and `twin_gate` give it for
authentication on halting inputs alone. The predicates `check` and
`answer` contain no sensor or gate parameter.

## Scope of the contradiction

Lean proves termination witnesses and correctness of the finite tests
with fixed advice. Fair enumeration of finite two-counter tables,
configurations and naturals, and the undecidability implication, are
ordinary computability arguments outside the formalization.
[Dudenhefner, FSCD 2022, Definition 2 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16)
gives undecidability for CM2. The [source model](../../../Rule30/TwoMachine.lean)
implements CM2 by using fall-through for increment and the zero exit
and a halt label for out-of-range targets. Thus even the existence of
the proposed fixed finite advice yielding such a decision algorithm
is impossible.

The two results leave open the physical readout problem. In particular,
a clock with an input-dependent spatial displacement can carry
information not available to the common moving observer.

```sh
lake build Rule30.CopperGuardSuffixResult
```
