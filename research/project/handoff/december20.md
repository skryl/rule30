# Universality checkpoint, 20 December 2026

**Rule 30 universality remains open.** The original fixed source
now has an exact one-bit signal. Each externally installed command
produces a physical display and stationary alarm. The challenge is
reusing the display without installing a new board. Do not assume
the smaller eight-rule tables are universal. Their halting problems
are decidable on Weave starts.

## Current priorities

1. [Remove the step limit on five-rule Bobbin](../../../Rule30/BobbinLogicReturnCallsDriver.lean).
   The [compiler](../../../Rule30/BobbinLogicReturnCallsTag.lean) simulates
   any finite number of cyclic-tag steps in one installation, twelve
   sweeps per step. Each binary input with a given length uses the same
   control words. [Interior gaps need different timing words](../../../Rule30/BobbinLogicReturnCallsDeadline.lean).
   Seek renewal when appending, or a different layout with a reusable head.
   The full physical transfer remains a separate problem.
2. [Keep a count while branching on it](../../bobbin/relay/GROWTH.md).
   The controller supports all 36 choices of bit and signed update.
   The [reset](../../../Rule30/BobbinRelayRailFifteenBranchPickFlipReset.lean)
   can use the generated zero flag only by losing the count.
   Check that a proposed extension reuses the updated count and
   changes the next operation. A moving readout is still an external test.
3. [Reuse both division results](../../track/spool/quotient_field.md)
   in the eight-rule construction. The decision currently drives
   [two-bit operations on fresh cells](../../../Rule30/TrackSpoolQuotientFieldWindowReuse.lean).
   Tie these writes back to the next command.
4. [Meter](../../../Rule30/LampStopOctaveMeterSelect.lean) couples the
   first request and its independently stored bit to a signed count
   comparison. The fixed alarm is exact even for negative final values.
   A comparison after a finite list still needs a way to continue
   with a new instruction selected by that comparison.

## Reusing a counter and driving a detector

The [three-instruction theorem](../../../Rule30/LampStopOctaveBinaryAlarm.lean#L70)
applies to any two-counter program and binary inputs. The detector
recognizes an absorbing stop by the third step. The controller needs
only four classes for the first input. It cannot recover arbitrary
updated counts from these classes. The [recurring controller](../../../Rule30/LampStopOctaveFeedback.lean#L57)
implements every eight-state transition table with moving reports.

The [division experiment](../../track/spool/quotient.md) provides a
more direct test of storage. In one pair of instructions on the same
counter, a generated high is causally necessary for both its successor
and the stationary alarm outcome. A priority is to bring this array back
to an independent consumer without a second installed copy.

The [15-trit register](../../bobbin/relay/FIFTEEN.md) escapes the
[seven-trit transport law](../../bobbin/relay/RIGID.md). Increment,
hold and guarded decrement share one fixed width and depth. At every
legal prefix the raw cells give a nonzero test alongside both order
bits. The stored bit now selects a change even for arbitrarily large counts.
Resetting from the count to a Boolean loses the old magnitude.

## Two instructions on one board

The [Twin layout](../../track/spool/twins.md) now covers **two arbitrary
successive live counter instructions**, including all their intermediate
tag commands. The [joint theorem](../../../Rule30/TrackSpoolDuoPathJoint.lean)
gives the full binary queue displays, both zero tests and an all-time
stationary alarm for the destination of the second instruction. The
reader samples the eastern displays and concatenates enabled groups
using finite masks. Both branches are installed ahead of time.

Two distinct causal paths have been checked.

* A [selected bit](../../../Rule30/TrackSpoolDuoPathWitness.lean)
  of the first eastern tape can redirect the next moving decision.
* A [surviving western marker](../../../Rule30/TrackSpoolDuoPathExample.lean)
  can reverse the second decision and the stationary alarm without
  changing any eastern display. The west uses its own input copy.
  A [standalone version](../../../Rule30/LampStopBankDualAxis.lean)
  needs only one bitmap per counter.

The western firing opportunity comes **before** the eastern displays
return. It cannot be evidence that the display caused that alarm.
On valid starts the fixed universal interpreter follows labels
3 → 4 → 5. Its first two instructions alone cannot decide what the
user's program will do.

Priority is a repeatable token transfer that also drives the detector.
Use the surviving-marker test on both paths. Avoid replacing an
in-orbit branch by an observer choosing the next panel. Keep the
five-rule source search active. The [two-way adder](../../bobbin/logic_return/Exchange.md)
and [finite phase programming](../../bobbin/logic_return/Channel.md)
are source results with finite scripts. They need a recurrent controller.

The memory experiments supply complementary tests. A [computed address](../../general/grid_revisit/INDIRECT.md)
can choose a stored instruction. [Linked gates](../../general/ring_scan/LINK.md)
read actual generated operands. [Repeated visits](../../general/ring_scan/RELEASE.md)
give independent registers or nonlinear scans for any prepared finite
length. [A hidden bit](../../bobbin/relay/PROFILE.md) can survive
indefinitely. The challenge is to make the address, write and next
instruction part of one recurring physical process.

## What to use next

| Route | Verified result | Next question |
| --- | --- | --- |
| Universal eight-rule source | [Forecast](../../track/spool/forecast.md) proves the original compiler has a single decisive strip bit. The same physical board displays the rewrite and receives a stationary alarm. [Two reads](../../track/spool/herald.md) suffice on the prefixed pop stream. | Remove the external per-command transfer. Preserve the two equal-width cases and the all-time test. |
| Finite physical observation | [Quad](../../track/spool/quad.md) reaches 2h + 9 passes on the actual universal table. The [historical test](../../../guide/universality.md#what-the-external-reader-verifies) has a separate external reader. | Supply the next complete command physically and preserve both of its data-dependent phase choices. |
| Small eight-rule source | [Decision procedure](../../track/spool/settle.md) for all Weave words in both phases when the payload is repeated 01. The [boundary construction](../../track/spool/edge.md) embeds arbitrary suffixes in this decidable system. | Transfer the physical gates to a different payload. Avoid a search for a universal compiler into these Weave starts. |
| Physical eight-rule alarm | [Shuttle](../../general/lamp_stop/SHUTTLE.md) and [Relay.result](../../../Rule30/LampStopShuttleRelayResult.lean) have an exact recurring alarm and single-row configurations through four passes. This family computes parity. | Preserve the phase and branch on more than parity while allowing unbounded reuse of storage. |
| Five-rule compiler | [Controller search](../../bobbin/logic_return/Anchor.md) and [finite test](../../../Rule30/BobbinLogicReturnSampleGrid.lean) for repeated-word register encodings. For 50 sweeps, exact agreement on 36 × 36 pairs implies agreement everywhere. | Find controller words satisfying [every branch](../../../Rule30/BobbinLogicReturnSampleResult.lean) for a universal program. The test tapes themselves may be huge. |
| Five-rule storage | [One-bit recursion](../../bobbin/relay/RECURSION.md) with periodic exteriors supports indefinite reuse. | Make an unbounded sequence of independently stored data letters control these choices. |
| Registers | [All two-bit maps](../../general/grid_revisit/WHEEL.md) run on a live phase and delay. [Zero tests](../../hidden_tile/follow/DEADLINE.md) can consume arbitrarily large delays. | Generate the instruction, address and new content from earlier state on one orbit. |

In the separate Shuttle and Relay experiments, the alarm and configuration displays serve
different purposes. The alarm tests one fixed eight-cell pattern at
every tick. The displays use scheduled dates and changing positions.
[Flipping just the displayed cursor](../../../Rule30/LampStopSailDriver.lean#L72)
changes the entire future alarm. That test compares two runs. The
ordinary run has no intervention. Its last display uses a very large
delay determined by input length.

## Reproduce the classification

```sh
lake build Rule30.TrackSpoolDecideCorrect Rule30.LampStopShuttleRelayResult
python -m research.track.spool.settle 1011101 --check
python -m research.track.spool.settle 10011101 --check
python -m unittest tests.python.track.test_track_spool_settle
```

The first input reaches perpetual doubling after four turns. The
second empties in six. Both runs start at phase 4. The scope and
proof of the stopping test are in [settle.md](../../track/spool/settle.md).

[Earlier checkpoint](README.md) · [Proof standard](README.md#what-would-count-as-a-proof)
