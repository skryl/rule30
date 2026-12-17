# Why a finite listener cannot tolerate every thinning

The [one-date cache](../latch_cache/README.md) needs an
unbounded timestamp. For the two fixed latch interpreters, no finite
sequential machine receiving a tick at a time solves the same problem
with arbitrary deletions and restart at the first retained pulse.

The machine sees one on a retained launch and zero on every other tick.
It may change state and report on **every tick**, including quiet ones.
It starts in a fixed state at the first retained date. The same obstruction
holds if the pulses are read dates instead of launches.

## The two inputs

Use one two-label program. At label zero, decrement X and go to label
one on a positive input. If X is zero, leave it zero and stay at label
zero. Label one halts. Start at label zero with Y zero and X either
one or zero.

For any such finite listener, choose one infinite list of command indices
to retain on both installations. The list can begin arbitrarily late and
its gaps can exceed any prescribed sequence of lower bounds. With the
observer clock reset at the first retained date, it has

* the same state before every retained pulse on both runs,
* the same answer to whether it reported between each pulse and the next,
  including the first tick of the interval and excluding the last,
* the same answer to whether it ever reported at all.

On exactly these two streams, the launch cache reports arbitrarily late
for X equal to one and never for X equal to zero.

## Proof

Add one bit to the listener state to record whether it reported during
the current interval. If the enlarged machine has at most N states, then
from every starting state its quiet transition repeats in at most N
steps. Every resulting period divides N factorial. Thus any two intervals
of length greater than N and divisible by N factorial have the same effect
on the listener and the report bit. Each interval consists of one pulse
followed by silence.

Color a command index by the pair of timestamps on the two runs, reduced
modulo N factorial. Some color occurs infinitely often. Retain a sufficiently
sparse subsequence of that color. The two runs can have different colors
in their respective coordinates. Resetting both clocks at the first
retained pulse makes every later interval on both runs a multiple of the
required period. Induction over the retained pulses now gives the same
state and report answers.

[Silence.indistinguishable](../../../Rule30/DoubleRelayBobbinTrackLatchFinite.lean)
works for **any two strictly increasing date streams**.
[Silence.script_separation and Silence.fixed_separation](../../../Rule30/DoubleRelayBobbinTrackLatchSeparation.lean)
combine it with the two-counter examples and the positive cache theorem.
The proof uses [actual tick histories](../../../Rule30/DoubleRelayBobbinTrackLatchTicks.lean)
of `FiniteDriver.Machine`, including outputs on silent ticks.

This result concerns arbitrary thinning and a receiver that starts with
the retained stream. It leaves open other input models, including a
promise of intact intervals, an external source of command labels or an
observer reading additional Rule 30 cells.
