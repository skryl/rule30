# Universality checkpoint, 20 December 2026

**Rule 30 universality remains open.** The original fixed source
now has an exact one-bit signal. Each externally installed command
produces a physical display and stationary alarm. The challenge is
reusing the display without installing a new board. Do not assume
the smaller eight-rule tables are universal. Their halting problems
are decidable on Weave starts.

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
