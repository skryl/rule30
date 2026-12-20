# Universality checkpoint, 20 December 2026

**Rule 30 universality remains open.** The main advance is a distinction
between the eight-rule programs. The one with an established universal
source and the one with the strongest physical demonstrations have
different instructions. We can now prove that changing only the
encoded Weave input of the latter cannot bridge that gap.

## What to use next

| Route | Verified result | Next question |
| --- | --- | --- |
| Universal eight-rule source | [Fixed.correct](../../../Rule30/DoubleRelayBobbinTrackFixed.lean) compiles two counters. The [finite observation](../../track/spool/switch.md) through pass 2h + 7 includes one controller operation. The separate [external test](../../../guide/universality.md#what-the-external-reader-verifies) verifies a proposed history. | Can generated records from this payload direct the next physical substitution and halt test? |
| Small eight-rule source | [Decision procedure](../../track/spool/settle.md) for all Weave words in both phases when the payload is repeated 01. The [boundary construction](../../track/spool/edge.md) embeds arbitrary suffixes in this decidable system. | Transfer the physical gates to a different payload. Avoid a search for a universal compiler into these Weave starts. |
| Physical eight-rule alarm | [Shuttle](../../general/lamp_stop/SHUTTLE.md) and [Relay.result](../../../Rule30/LampStopShuttleRelayResult.lean) have an exact recurring alarm and single-row configurations through four passes. This family computes parity. | Preserve the phase and branch on more than parity while allowing unbounded reuse of storage. |
| Five-rule compiler | [Controller search](../../bobbin/logic_return/Anchor.md) and [finite test](../../../Rule30/BobbinLogicReturnSampleGrid.lean) for repeated-word register encodings. For 50 sweeps, exact agreement on 36 × 36 pairs implies agreement everywhere. | Find controller words satisfying [every branch](../../../Rule30/BobbinLogicReturnSampleResult.lean) for a universal program. The test tapes themselves may be huge. |
| Five-rule storage | [Repeated writes](../../bobbin/relay/BUS.md) reach earlier registers. | Make a later execution choice depend on the rewritten information. |
| Registers | [Synchronized commands](../../hidden_tile/follow/SCRIPT.md) and [accumulation](../../general/grid_revisit/FOLD.md) work over arbitrary finite input lengths. | Generate the instruction, address and new content from earlier state on one orbit. |

The alarm observations and source configuration displays serve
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
