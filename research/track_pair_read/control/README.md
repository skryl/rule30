# What a time-only address can do by itself

**A single high on a prescribed path can recognize all halting
two-counter computations even if the entire row just shifts right.**
The exact same finite patch, clock, path and bits also work on Rule 30.
This is a negative control for interpreting moving-path results.

[Control.cm2, twinCM and shiftOnly](../../../Rule30/TrackPairReadControlResult.lean)
prove the halting equivalences.
[Control.same](../../../Rule30/TrackPairReadControlStream.lean) proves equality
of every observation, including those between the positive hits.
No state, prior bit, phase wire, program input, or queue data are fed
to the reader. Its entire decision is the current bit. The trajectory
is a function of absolute time and a fixed cyclic tag table. All
halting inputs have bounded gaps between highs. All nonhalting inputs
are silent forever.

## The input and its position

Let \(K=B(w)\) be the ordinary low-first queue code and \(P\) the
period of the fixed header. Translate the ordinary queue patch west
by \(S(K)=8(P+1)K^2\). Both tails stay zero. Translation preserves the
complete Rule 30 calculation up to a spatial offset. No bit is changed
and the translation is computable without running the program. However,
this also places every possible input in a different interval. With
\(r\) the original right edge, a single initial sample at \(r-S(a)\)
is high exactly when \(K=a\).

## What the address calculates

On ordinary tick \(t=Pu\), set \(e\) to the number of trailing zeros in
\(u\), counting zero itself as rank zero. Ignore \(e<C=16(P+1)\).
Otherwise take \(n=\lfloor\log_2\lfloor e/C\rfloor/7\rfloor\). The
proposal \(h\) has the \(n\) low bits of \(\lfloor e/(C\,2^{6n})\rfloor\)
in low-first order. Each possible proposal has a rank, including the
empty proposal. Let \(v\) be the word emitted by the ones of \(h\) in
their prescribed table phases.

Read a guaranteed blank on unused ticks, on oversized outputs, or if
the following difference is negative. Otherwise sample this site.

\[
   a=B(h)-8^{n-|v|}B(v),
   \qquad x(t)=t+r-S(a).
\]

The same packed arithmetic used for the [four-state
monitor](../overview/README.md) computes the difference using a constant
number of clock-word operations for a fixed table, counting multiplication,
integer division, shifts, bit length and Boolean operations as unit cost.
[Control.space](../../../Rule30/TrackPairReadControlKey.lean) bounds the packed
workspace, and \(S(a)\le e\). The address stays within logarithmic
distance of the right-moving frame. It can make large jumps.

By the periodicity of the moving frame, after any multiple of \(2^e\)
strobes the entire relevant eastern prefix agrees with its initial
value. The same statement is immediate for Rule 240, the right shift.
Thus the physical bit checks \(B(w)=a\). By the
[non-overlap lemma](../../../Rule30/TrackPairReadAlgebra.lean) this is equivalent
to \(h=w\,v\). The finite equation is exactly the halting-history test.
For a successful rank \(e\), the arithmetic progression
\(t=P2^e(2k+1)\) reports for every natural \(k\).

The address enumerates proposed histories and the initial placement
provides a lookup table for the input. That is why the test also works
on a pure shift. This does not establish a stationary halt or show
that the other observation protocols can be replaced by a shift.

```sh
lake build Rule30.TrackPairReadControlResult
python -m unittest tests.python.track_pair_read.test_track_pair_read_control -v
```

The Python checks evaluate the arithmetic at actual dates on Rule 240.
The equality to Rule 30 at these enormous dates is a Lean theorem.

## A monotone path and a stationary single bit

The [bounded-speed version](../../../Rule30/TrackPairReadControlWalkData.lean)
visits a candidate by an excursion from the blank ray. It pauses once
relative to the moving frame, then comes back. Absolute velocity is
always 0, 1 or 2. The sample is a fixed `100` now and `10` one tick
later, each starting at the current path position. The sensor receives
neither the time nor the displacement. In both Rule 30 and Rule 240,
those five readings force displacement 1. During excursions that can
happen only at the designated pause. A correct guess gives exactly
the rightmost high and its blank neighbors. `Walk.identical` proves
that the resulting alarms agree at **every ordinary tick** on the two
rules. Raw samples between the pauses need not agree.

For epoch \(u=\lfloor\log_2\lfloor t/(2P)\rfloor\rfloor\), the midpoint
is \(m=3P\,2^u\). Compute the preceding proposal using the trailing
zeros of \(u\). A valid candidate \(a\) gives excursion depth
\(b=S(a)+1\), and an invalid one gives depth zero. The path is

\[
  x(t)=r+1+t-\max(0,b-\max(0,m-t,t-m-1)).
\]

This timing stretches the single-bit control, so the new theorem
guarantees arbitrarily late appointments without a bounded-gap claim.

An even simpler control keeps a **single high permanently stationary**
at \(r-S(K)\), with all other cells zero. Read one site \(x(t)-t\)
per tick and report on two consecutive highs. The path moves at most
one cell per tick and stays within \(1+\log_2\log_2 t\) of \(r\), with
logarithms truncated at zero. The two highs coincide exactly with the
other control's alarms. [Walk.identity](../../../Rule30/TrackPairReadControlWalkResult.lean)
proves the equivalence to arbitrary two-counter halting. This example
places all the work in the input location and the external path. It is
a reason to distinguish such paths from a fixed-site physical result.

```sh
lake build Rule30.TrackPairReadControlWalkResult
python -m unittest tests.python.track_pair_read.test_track_pair_read_control.WalkTest -v
```

The local check enumerates every six-bit neighborhood on each rule.
For the long waits the test stores the exponent and the signed distance
from the midpoint. It never constructs a timestamp with \(2^{528}\)
bits.
