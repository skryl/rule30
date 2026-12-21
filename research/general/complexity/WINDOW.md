# A time limit for reusing a count-preserving zero test

A field that transmits the twelve-tick Q clock for long enough loses
the ability to distinguish a live count of zero from one while retaining
both counts. The bound depends only on field width. It applies even
when the field is redesigned for each installation.

| Hypothesis | Lean consequence |
| --- | --- |
| Q arrives in phase for a contiguous interval of length 47w + 22 at ray w | All intervening trit histories have period dividing 12 |
| One exact return of k whole periods with 12k ≥ 47w + 22 | Every Q preload fixes the first w raw bits |
| A count-preserving sensor runs in d ticks and returns k periods during preparation | 12k < 47w + 22 ≤ 94d + 868 |
| A schedule meets the two-placement and timing conditions below for 94m operations | Final elapsed time plus one is at least 2ᵐ times initial elapsed time plus one |

The result limits a particular installation method for the
[branching-program scan](SWEEP.md). Other encodings can change counts,
depend on the following data, or use different clock phases.
The bound leaves open a polynomial-cost implementation of a
growing branching program and L-hardness of explicit prediction.

## Why finite transmission suffices

The [earlier lift proof](../../bobbin/relay/TWENTY_THREE_LIFT.md)
handles unboundedly many exact prewind lengths for one fixed field.
A compiler can instead choose a new field for each finite length.
[The finite theorem](../../../Rule30/ComplexityWindowBound.lean)
uses a single interval starting at any time s, with the same reference
phase as Q at s.

The proof tracks overlapping windows of 22 trits, working back from
the outgoing clock. A candidate window defines a directed edge between
its two length-21 ends. Short forbidden factors exclude some edges.
The rest have two ranks measuring available overlap in opposite
directions. The checker caps these ranks at 34 and 12. Far enough
from both ends the edge must be among 1,969 retained windows.
[One step back](../../../Rule30/ComplexityWindowSpan.lean) costs 47
ticks, including one neighbor needed by the inverse rule. In the
time indexing of the proof, a span starting at s continues at s + 13.

After w steps at least one window remains. The forward pass from Q
uses only 168 windows. Each gives equality of the leading trit and
the trit twelve ticks later. When the input history has period 12,
one such equality forces period 12 on the next ray by the local
recurrence. Induction gives the entire intermediate history.
The [packed certificate](../../../Rule30/ComplexityWindowData.lean)
uses 758 forbidden words, 42,209 witness hints and 2,517 rank entries.
The Lean kernel checks the implications, including overlap and
membership. Hash displacements only suggest slots. Every positive
membership check compares the complete key.

## From returned clocks to a schedule

A [sensor](../../../Rule30/ComplexityWindowSensor.lean) only needs
to work on counts 0 and 1 with the same remaining tape. It returns
the count and a carry equal to the zero test. No final tape equality
is required. A twelve-tick delay converts 1 to 0 while preserving
the old carry. With a fixed field prefix this delay would commute
with the test and force two different carries in one state.
Independently, the raw observations at offsets 6 and 9 must be
reachable by the two inputs. The light cone gives w ≤ 2d + 18.

The [installation hypothesis](../../../Rule30/ComplexityWindowStock.lean)
fixes a w-bit prefix independent of the continuation. At installation
its remaining tape is an r-period preload of any continuation.
After j periods of preparation the remaining tape must again be a
k-period preload of that same continuation, for every continuation.
[Faithfulness of the boundary action](../../../Rule30/ComplexityHistory.lean)
forces k = r + j and transmission of the entire j-period history.
It is insufficient to check this equality on the blank tape alone.

Let aᵢ = 12j be the accumulated age at operation i. Suppose the
next age is at least aᵢ + d + 10. Then aᵢ < 94d + 868 implies
95aᵢ < 94aᵢ₊₁. The [schedule theorem](../../../Rule30/ComplexityWindowSchedule.lean)
allows distinct widths, tapes, durations and preload counts at every
step. [Summing the inequalities](../../../Rule30/ComplexityAges.lean)
gives aᵢ₊₉₄ + 1 ≥ 2(aᵢ + 1). This conclusion depends on the
stated placement and age hypotheses. It gives no general lower
bound on the time required by Rule 30.

## Reproduce the check

```sh
python -m research.general.complexity.window
RULE30_WINDOW=1 python -m unittest tests.python.general.test_complexity_window
LEAN_NUM_THREADS=1 lake build Rule30.ComplexityWindowSchedule
```

[The generator](window.py) reconstructs all five packed tables from
the trit rule. The Lean check uses the stored tables and does not
invoke Python.

## Sparse counts and changed outputs

[The two-response theorem](../../../Rule30/ComplexityWindowResponse.lean)
also covers tests that change the counts. Fix one incoming bit and any
two supported input counts l and l + i. Let the responses be (p,c)
and (m,b), where each pair consists of a count and a carry. Both
responses must return the continuation supplied to the installer,
for every continuation. The intermediate counts can be unspecified.

If the age 12j reaches 47w + 22 under the same two placements, then

```
m = i + p      and      b = c.
```

The field must preserve separation and the control bit cannot distinguish
these two inputs. To see why, delay the higher input by 12i ticks.
The lower input now sees the same installation on the continuation
advanced by i Q periods. This commutation follows from
[the long preparation](../../../Rule30/ComplexityWindowRigidity.lean).
The two responses put the latter advance on the output continuation.
A change of continuation cannot affect the outgoing clock history
because the upstream prefix is fixed. Faithfulness forces an exact
i-period Q history there. Concatenating that history with the lower
response recovers the higher output count and carry.

For a changed control bit, [the light-cone estimate](../../../Rule30/ComplexityWindowRange.lean)
becomes w ≤ 2(d + 12 min(m,p)) + 18. Only the earlier output countdown
endpoint needs to be read. If each operation costs at least
d + 12 min(m,p) + 10, the 94-operation doubling bound still holds.
The weaker count-preserving theorem above dispenses with the
requirement to return the continuation unchanged.

The [general drifting layout](../../../Rule30/ComplexityDriftLayout.lean)
permits a joint transformation of a sensor, a correction block and the
rest of the board. It does not require the two separate placements
used here. The stronger bound does not exclude that more general
approach. Run `lake build Rule30.ComplexityWindowRange` for the
two-response result.

## The original whole-pulse layout

The [branching-program theorem](../../../Rule30/ComplexityWindowLayout.lean)
specializes the bound directly to `Trigger.Layout`. For **every** trigger
at positive width, the budget is at most 94 vertex slots. Here each
vertex has the same trigger. Its installation at zero leaves a fixed
prefix and a preload of the remaining board. Its installation after
any earlier slots satisfies the second placement condition. Faithfulness
then forces elapsed time at vertex t, numbered from zero, to be exactly

    t × (d + 3,636(2n + 2)).

Here n counts the states and d is the trigger duration. At t = 94
this violates the strict age bound. No assumption on the cost of
printing the board enters this result. A joint preparation which
changes the sensor together with the next component has a different
contract. Run `lake build Rule30.ComplexityWindowLayout`.

## Linear trigger time with unrestricted preparation

[The duration bound](../../../Rule30/ComplexityWindowDuration.lean)
applies even when the initial packing may combine all inputs. A
`Trigger n` of duration d satisfies

    24n < 95d + 880.

It needs linear time in the number of states. This is compatible with a
polynomial-cost scan. The 94-slot bound above concerns a particular
layout and is independent of this timing argument.

Only three responses matter. Fix one stock, require the right count and
zero flag at 0 and 1, and preserve the count at a larger input i. On
this last run the input pulses last from tick 0 through 12i − 1 and the
output pulses from d through d + 12i − 1. If their overlap has length
at least 47w + 22, the same 22-trit window proof forces all w intermediate
rays to have period dividing twelve during the incoming clock. To compare
histories, take the same interval of ordinary ticks on both boundaries.
The two inverse traces can have different phase offsets. Every rotation
of Q passes the window check. Undoing the incoming pulses shows the
original w bits were fixed under a full Q period. This contradicts the
test at 0 and 1.

In fact the [overlap theorem](../../../Rule30/ComplexityWindowOverlap.lean)
works for different pulse counts on the two sides. An incoming i and
outgoing j on any run with this same stock must satisfy

    12i < d + 47w + 22    or    12j < 47w + 22.

The run need not return the stock or expose any particular control bit.
When j = i, the light cone gives 12i < 95d + 868. Apply this at
i = 2n − 1 to get the bound for a trigger. Run
`lake build Rule30.ComplexityWindowDuration`.

## Bounded output or translation

A fixed sensor that returns every continuation has an additional
restriction. Write w for its width and d for its time. Fix the input
control bit. Suppose that for each incoming count i the sensor
produces a count f(i) and control bit q(i). Require the following.

* The installer may be an arbitrary function of the supplied
  continuation. Its first w cells are independent of that continuation.
* Every response restores the supplied continuation at the outgoing
  boundary. The two sides use the same Q pulse register.
* Width, duration and installer stay fixed as the count changes.

[The classification theorem](../../../Rule30/ComplexityWindowDichotomy.lean)
gives two possibilities. Either f is bounded, or

    f(i) = i + f(0)    and    q(i) = q(0)    for every i.

The unbounded case also constrains the other input control bit when
it uses the same installer. No particular preparation clock or stable
downstream background is assumed. A destructive zero test with a
bounded output can still operate, and an external observer can read
a zero signal without feeding it to another instruction.

A **finite** form works for a sparse set of supported counts. Suppose
two supported inputs l and l + i with a common incoming bit give
different outgoing bits, or their outputs p and m fail m = i + p.
Then for *every* supported input k and output j, even on the other
incoming bit,

    12k ≥ d + 47w + 22    implies    12j < 47w + 22.

Here is why one long response is enough. If the inequality fails, the
two pulse trains overlap long enough to make the field return after
one input pulse. Compare the original run one pulse later with a
second launch on the continuation advanced by one pulse. Their
incoming traces for d ticks agree. The first w cells match because
the original field returned. At d ticks the remaining tapes agree
because the original run has already produced one outgoing pulse
after its nominal finish. [Reversing these d ticks](../../../Rule30/ComplexityWindowTransport.lean)
shows that installation commutes with one pulse on the entire tape.
The comparison uses a separate launch in the proof only.

It now commutes with i pulses. As in the sparse analysis above,
delaying the higher input by i pulses and using the lower response
transfers precisely i pulses to the outgoing boundary. This
preserves both spacing and the outgoing bit. Unbounded f supplies a
long response because the finitely many short inputs have a common
finite bound on their outputs. The [Lean proof](../../../Rule30/ComplexityWindowDichotomy.lean)
checks the finite cap as well as this last step.

Run `lake build Rule30.ComplexityWindowDichotomy`.

## Copying a transition between clocks

Suppose a counter is represented by the length of a clock train. A
possible way to retain its length is to send both ends of the train
through a field at the same speed. The following obstruction concerns
**exact copies** of the trits at and after the first end. It applies on
a finite interval of one Rule 30 orbit and uses no installer hypothesis.

At the cut r and tick t, observe sites t+2−r and t+1−r. The trit is 2
if the second bit is high, 1 if only the first is high, and 0 otherwise.
Choose a starting tick s, width w and positive delay d.

* At tick s the input differs from the expected clock symbol.
* For the next l ticks the input agrees with a clock of period p.
* At cut r+w and tick s+j+d the trit equals the one at cut r and tick
  s+j whenever j ≥ 0 and j+d ≤ l.

Then **l < p × 2ʷ + d**. For the 12-tick Q pulse, in any phase,
**l < 47w + 33 + d**. If the last observed Q pulse ends in the
reference phase, the 33 improves to 22. The [break theorem](../../../Rule30/ComplexityBoundaryBreak.lean)
gives the general and Q bounds together with the exact cost of phase alignment.

To see the reason, read the finite history backwards from its last
tick. The [strip action](../../../Rule30/ComplexityBoundary.lean) on
a single ray determines each preceding bit by XOR with a function of
two already available bits. Under periodic input each ray at most
doubles the period. With the actual end state held fixed, replacing
the observed clock segment by its infinite periodic extension yields
a periodic output of period dividing p × 2ʷ. One complete period of
agreement suffices to force agreement on the extension.

In reverse order a positive forward delay means that the output at
index i is the input at index i+d. Each output depends only on input
indices through i. Once the first d trits agree, induction forces all
earlier trits to follow the same periodic extension. This contradicts
the deviation at s. For Q the [window certificate](../../../Rule30/ComplexityBoundaryClock.lean)
forces the needed periodicity after just 47w+22 ticks. The
[orbit proof](../../../Rule30/ComplexityBoundaryOrbit.lean) identifies
the reverse calculation with the two physical sites on the actual
orbit. Neither tail is restricted.

This argument leaves open transitions that change their encoding,
consume a marker, or behave differently at the two cuts. A clock on
its own, with no earlier deviation, also falls outside the obstruction.

```sh
LEAN_NUM_THREADS=1 lake build Rule30.ComplexityBoundaryBreak
```

## Changing the entry marker

There is a stronger obstruction when both cuts see long clock trains.
No copying condition is required, and the two periodic patterns may
differ. At a common tick T look back at the most recent consecutive
clock ticks at each cut. Call their numbers l at the first cut and m
at the cut w rays farther west. Assume each run is preceded by a
trit that differs from its own expected clock.

| Periods at the two cuts | Sufficient downstream length | Consequence |
| --- | --- | --- |
| p and q, any two patterns | m ≥ p × 2ʷ + q | l ≤ m |
| Q with independent phases | m ≥ 47w + 33 | l ≤ m |

Thus the last downstream mismatch can only be simultaneous with or
earlier than the last upstream mismatch under these conditions.
A changed symbol at the entry cannot delay both ends of a sufficiently
long pulse train moving through a fixed strip.

For the general proof, extend the upstream clock indefinitely backwards,
keeping the observed end state of the strip. Its output then has a
period dividing p × 2ʷ. Two periodic words that agree for the sum of
their periods agree everywhere. If l were larger than m, the [extension
argument](../../../Rule30/ComplexityBoundaryOverlap.lean) would force
the downstream clock to agree for l ticks as well. For Q the linear
certificate replaces the general period bound. Aligning the upstream
phase discards at most eleven ticks. The [physical theorem](../../../Rule30/ComplexityBoundaryEntry.lean)
allows arbitrary sites of origin via translation, nonblank backgrounds,
and any phases at the two cuts.

A computation can still use a departure **from** a clock, a short
intervening train, or a growing strip. The entry obstruction by itself
does not give a complexity upper bound on Rule 30 prediction.

```sh
LEAN_NUM_THREADS=1 lake build Rule30.ComplexityBoundaryEntry
```
