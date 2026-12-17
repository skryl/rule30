# A fixed-column alarm for a delivered halt packet

The source runs [six actual cyclic-tag steps](../tag/README.md) of
`ε, ε, 011` on the closed sixteen-word dictionary. A common western
program then runs the [retry controller](../pin_retry/README.md).
On a halting input the sender keeps producing `0110` at site 42512.
A second site, −884, recognizes successful deliveries without a clock.
Lean checks **every possible starting tick**, including the tag run,
the initial data frame, edits, and windows crossing frame boundaries.

## What the sensor accepts

Each visit costs 541959 ticks. Number the visits from zero after the
662650-tick prelude. They have one writable sample at site 42512,
440031 ticks into each visit. A five-visit frame contains four payload
samples and a check sample. The initial payload is `1000` on a
halting input and `0000` otherwise.

The detector is the existing [Long test](../beacon_long/README.md)
at site −884. It can read the dense word or use seven initial samples
`0111001` and 372 specified highs. No phase or instruction number enters
the detector. For zero-based retry index `k`, the only possible starts
are

```
5542390 + 2709795*k
```

A match at this start is equivalent to all three conditions.

* The original tag run eventually empties.
* Its generated opening high survives at visit 0.
* Visits `5*k+5` through `5*k+8` actually receive `0110`.

This equivalence holds for **arbitrary replacements on the writable
pin**, even attempted false positives on an ordinary source. It is a
condition on the source and delivered bits, with no protection against
changes elsewhere. Changing a later check sample cannot undo the
earlier alarm. On an erasure channel only the two high samples at
`5*k+6` and `5*k+7` need to survive after startup. Erasing the opening
high suppresses the sender. With successful startup, any number of lost
copies may separate two successful ones.

| Read | Last offset | First possible completion |
| --- | ---: | ---: |
| 379 sparse samples | 146963 | 5689353 |
| 146969 consecutive samples | 146968 | 5689358 |

The frame acknowledgment uses phase 5 only when the retained sender
is active and the received packet passes all four checks. Its two
pin choices land in the reset class of mark 2. It can therefore
replace mark 3 without changing future controller transitions.
A 16692-tick turn between the sixth tag step and the selection
table maps every possible tag result away from phase 5. The
table's blank interval excludes earlier starts, including a visit
to the empty tag word during the computation.

## Two physical interventions

On initial `011`, ordinary evolution is silent. Toggling site 168 at
tick 103892 suppresses the last append, changing the generated next
word from `011` to empty. The same initial row now gives the full
alarm train. All other sites at the edit stay unchanged.

On an active sender, erasing the actual first high of retry `n`
at site 42512 and tick `4354435 + 2709795*n` removes exactly that
alarm. Ordinary Rule 30 from the changed row has its first match at
relative tick 3897750 and then every 2709795 ticks. The erased bit is
high before intervention. The experiment supplies no silent opcode.

## Broadcast with the same initial board

Put a blank right tail beyond cell 37. Choose the last retry index
`N ≥ 0` to cover, set `w = 5542390 + 2709795*N + 147852`, and put
`D = 101 · 2^(w+43)`. The [Beam](../../forward_loom/beam/README.md) receiver has

* the pin at `D + 42512`,
* the detector at `D − 884`,
* the same match dates shifted by `D`, with every possible start
  from zero through `D + 5542390 + 2709795*N` checked.

All requested copies leave before tick `D`. Neither `N` nor the
losses enter the initial board. This is a finite guarantee at each
specified receiver. The same row supports arbitrarily long finite
guarantees by moving the receiver. The source's optional decision
edit at site 168 works across this line as well. In particular take
`Beam.branch` in `Beam.real_loss`, `Beam.one_loss`, and
`Beam.already_sent` to erase one received high **after** the source
has sent all requested copies. The later copies on the edited
receiver's orbit agree with those previous source emissions.
The delay proof uses the right-blank front and a large periodic
return along the characteristic. It makes no speed or compactness claim.

The direct board has a common ultimately periodic western exterior
and a common blank east. The period bound is an existence result.
The unedited source and the finite dictionary are autonomous. The
edits are comparison experiments. This construction does not provide
an unbounded queue or a universal tag interpreter.

## Check

Build `lake build Rule30.TagRelayApexLampPeriod`. The main theorems
in `Rule30.TagRelay.Apex.Pin.Lamp` are `authenticate`, `transition`,
`detects`, `Live.auth`, `Live.accepted`, `Live.recurring`,
`Live.all_ticks`, `Live.earliest`, `Live.first`, `Live.switches`,
`Live.one_loss`, `Live.recovered`, `Line.Link.reports`,
`Beam.switches`, `Beam.real_loss`, `Beam.already_sent`, and
`Beam.physical`.

Run `python3 -m unittest tests/python/tag_relay_apex/test_tag_relay_apex_lamp.py` for
the dictionary, reset, all ten-visit replacement patterns and dates.
With the native backends built, `python3 -m research tag_relay_apex_lamp 3 --cut`
checks a single full cone from the live branch through retry zero.
Add `--flip 6` to erase the first high. Add `--copies 2` to inspect
recovery. These optional multi-million-tick replays use substantial
time and memory and exercise the local station.
