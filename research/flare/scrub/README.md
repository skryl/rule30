# Erase four outgoing cells and the regenerated head still reports

Use the one-rule [Repeat program](../repeat/README.md). The only
appendant is `1`. Input `1` marks and regenerates the entire tape
every command. Input `0` empties in one step without a mark.

The first vertical `00` at site 2 ends at **tick 380** on the marked
input. Erasing the four cells described below gives exactly the same
time. In either run, changing only the generated head at tick 9
prevents the report forever. The receiver checks every tick.

## The physical loss

Start the ordinary [installation](../../../Rule30/FlareScrubSeed.lean)
with the period-143 Flare background `bit(38+i)` west of site 152.
At 152 write `0x4c000b8` for one or `0x44000b8` for zero, low bit
first. Continue east with zeros. The inputs differ only at site 175.

At tick 5 the **entire rows** differ at exactly sites 175 through
180. The next head ray is at site 179. On a diagnostic copy,
replace every site strictly west of that ray with the corresponding
cell of the unmarked run, retaining the two moving head rays.

| Tick 5 | 175–178 | 179–180 |
| --- | --- | --- |
| Marked | 1001 | 11 |
| Unmarked | 0110 | 00 |
| After erasure | 0110 | 11 |

This erases the whole western difference at that tick. It leaves two
distinguishing bits east of the erased cells. The remaining `0110`
in this table is the **unmarked** reference pattern. It has no Siren
meaning. [Cut](../../../Rule30/FlareScrubCut.lean) proves the three row
comparisons pointwise over all integer positions.

## An autonomous run with the same continuation

A second finite patch has the erased row at tick 5 with no edits.
Set sites below 9 to the same background. Starting at 9 write
`0x27d068b030a2643cbe710b5bcb4841f4627477be478` low bit first,
with zeros beyond it. Toggle only site 175 for the unmarked control.
[Replay](flare_scrub.py) constructs this patch by taking five
predecessors from the desired row, working from the blank east.
Lean verifies it in the forward direction.

On both installations the Binary clock has unit stride and a literal
program bit at 178. The first physical tap is 175. At tick 9 the
second tap is at **183** and its polarity is inverted. There the
generated one appears as a zero. The clocks are calibrated on
their respective initial patches. [Read](../../../Rule30/FlareScrubRead.lean)
proves the parse of the marked child, the unique durations of all
commands, and continued agreement on and east of the child's ray
after the erasure. In particular the erased row has a genuine parsed
continuation under the second clock.

| Run or diagnostic | First 00 ends |
| --- | ---: |
| Unmarked on either patch | Never |
| Marked on either patch | 380 |
| Marked with complete western erasure at tick 5 | 380 |
| Marked with generated head flipped at tick 9 | Never |
| Both edits | Never |

[Signal](../../../Rule30/FlareScrubSignal.lean) includes every earlier
observation, also those straddling the edits. [Result](../../../Rule30/FlareScrubResult.lean)
shows that once the early erasure is made, the entire remaining
trajectory equals that of the second autonomous installation.
Changing site 183 removes all high-head parses at that launch for
the corresponding clock. Infinite silence follows from a
[protected band](../../../Rule30/FlareScrubReport.lean).

The two ordinary patches are autonomous. The comparison that erases
the western difference and the tap veto are diagnostic interventions.
The theorem is specific to this erasure. It gives no immunity to
arbitrary errors, no arbitrary number of lost attempts, and no
unknown-time trigger from a universal source.

```sh
lake build Rule30.FlareScrubResult
make orbit_fast
python3 -m research flare_scrub --through 16384
python3 -m unittest discover -s tests -p 'test_flare_scrub.py'
```

The native runner samples each requested time before applying any
diagnostic changes at that time. Thus the tick-5 sample on the
intervention run shows the original six bits. Use the second
installation to see the post-erasure row directly.
