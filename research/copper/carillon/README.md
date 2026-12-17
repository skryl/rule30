# Recognizing a recurring latch by chronological observations

[Peal](../peal/README.md) starts with three simultaneous inputs. Here one four-state Rule 30 station takes **one sample per command** and carries the decisions between observations. The phase of the eight-command table is supplied. The point at which a 40-command cycle begins can be arbitrarily late.

## What the detector sees

On any supplied stream `s`, the station takes precisely 13,270 ticks per command. Its detector watches column −948. It matches a fixed 4,096-bit word twice, with starts 13,270 ticks apart. A match is dated by its first bit. Reading the entire match takes 17,366 ticks. The detector needs no start clock, command count or deadline.

The kernel proof [exact](../../../Rule30/CopperCarillonListen.lean) characterizes **every** match. Its date must be `13,270 j + 266,503`, for a command `j` divisible by eight with these five samples.

| Offset | 0 | 8 | 10 | 16 | 20 |
| --- | --- | --- | --- | --- | --- |
| Sample | 1 | 0 | 1 | 0 | 1 |

A new high at the start of an eight-command group supersedes a pending trial. This gives the two low guards. In the [stabilized latch](../../../Rule30/DoubleRelayBobbinTrackLatchPattern.lean) the four highs are at offsets 0, 10, 20 and 34 modulo 40. Both guards always pass at the desired start. The detector then fires exactly once every 530,800 ticks, with no intervening matches.

## Physical causation

The three decisions each occupy the same physical site 2, ten commands apart. On a valid trial the station returns a low there after command `j`, after `j+10` and after `j+20`. Conversely, for a group start these three physical lows suffice for a report. This is [wire](../../../Rule30/CopperCarillonReturn.lean).

[Witness and cause](../../../Rule30/CopperCarillonResult.lean) prove dependence on all three returns. In a diagnostic continuation, toggle site 2 on any one of these returns. Leave every other cell unchanged. The second detector window then fails at its original time. The working station runs with no such edits.

## Relation to the universal source

[fixed](../../../Rule30/CopperCarillonTiming.lean) applies to the fixed eight-phase latch compiler for arbitrary finite two-counter programs and initial registers. The same station can take either the actual moving-head values or the predicate on consecutive command-clock intervals modulo seven. On either complete supplied stream, eventual regular reporting is equivalent to source halting. Even if some true positives are omitted, every match still implies halting.

The station receives its sample-dependent update tables as a western field at initialization. A general infinite stream could require unbounded prior computation. **The moving reader has yet to deliver those samples to the station autonomously.** The statement with the universal source is conditional on this input interface.

For each finite prefix, [clip](../../../Rule30/CopperCarillonFinite.lean) gives an actual eventually periodic western field with a free eastern continuation. Fill the east with zeros for a periodic right background. All matches with `j+20` inside the prefix are preserved and no later ones are possible. A prefix covering as many post-lock cycles as desired therefore yields that many consecutive reports. The period of the western field has not been made uniform across all inputs. For full physical head streams a positive source also has an eventually periodic western field, by `permanent`.

## Reproduction

- `lake build Rule30.CopperCarillonResult` checks the complete proof.
- `python3 -m unittest discover -s tests -p 'test_copper_carillon.py'` checks all four incoming tokens and all 512 nine-bit windows, each combination of the five trial bits, and a native return trace when built.
- `python3 -m research copper_carillon` exercises two cycles in the native Rule 30 runner. AVX-512 replay checked 1,061,600 ticks of the sensor column, with matches starting at 266,503 and 797,303 only. This is a finite replay of the recurring sample pattern.
