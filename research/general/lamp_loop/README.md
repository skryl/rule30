# Repeated feedback through a stationary Rule 30 alarm

A short NAND instruction writes a register and data. The next instruction
uses both. Their effects can be separated by changing individual cells
on comparison copies. On the original orbit, a fixed detector sees the
outcome at sites 0 through 2. The outcome sets the time of the next
instruction.

The [main theorem](../../../Rule30/LampLoopResult.lean) gives a **short,
short, long** sequence starting in every 176 consecutive rounds. A round
is eight ordinary ticks. Every 26 rounds also contain a pair of short
instructions, so the comparison really has both outcomes. The command
bit on short instructions takes both values indefinitely. Its zero and
one cases recur within 37 and 33 rounds respectively. All are upper
bounds from arbitrary starting rounds.

These statements apply to every finite word in the
[Quick register](../lamp_nand/README.md), including the empty payload.
No external comparisons, writes or dates are supplied to the evolution.
The alarm `000` is compulsory on this family. Its eventual appearance
alone cannot distinguish halting from nonhalting programs. The growing
word retains its input by the existing
[injectivity theorem](../../../Rule30/QuickMemory.lean). The feedback
proved here uses the near end of that word. There is no claim that the
entire growing region is addressable.

## One physical sequence

The register starts a round with two equal copies at sites 1 and 2.
An enabled round has both copies high. The next tick then displays
`00101010` on sites −6 through 1, the fixed
[instruction detector](../../../Rule30/QuickPace.lean). Sites 3 and 4
are its NAND operands. A high answer gives another instruction eight
ticks later. A low answer requires an intervening recovery pass and
gives the next instruction sixteen ticks later.

Use the beginning of one guaranteed three-instruction sequence as tick
zero. The row at tick zero can itself be deep in an ongoing computation.

| Tick | Physical event |
| ---: | --- |
| 1 | The first instruction computes one. |
| 7 | Sites 0 through 2 display `001`. |
| 8 | Both register copies are one. The data at sites 3 onward has evolved for eight ticks. |
| 9 | The middle instruction computes one. Its command at site 5 comes from sites 4 through 6 of the preceding row. |
| 15 | The gate again displays `001`. |
| 16 | Sites 1 through 5 display `11001`. At least one of the last three cells differs from tick 8. |
| 17 | The next instruction sees operands `11` and computes zero. |
| 20 | Site 2 captures the value of site 4 at tick 16. |
| 23 | The stationary alarm sees `000`, its first hit in this sequence. |
| 24 | The register contains two zeros. Site 4 receives a new bit. |
| 25 | The instruction detector is quiet. |
| 27 and 29 | The freshly written fourth cell reaches site 1 twice. |
| 33 | The next instruction starts. Its four-cell field depends on the bit written at tick 24. |

The [empty-payload example](../../../Rule30/LampLoopResult.lean) starts
with the periodic western clock and just two ones at positive sites 1
and 2. Every site farther east starts blank. The first sequence starts
at tick 0 and another starts at tick 40. Their middle instructions at
ticks 9 and 49 select opposite command polarities.

## What is being compared

On any instruction with high NAND result, take the blank at site 2 as
input *a* and the command at site 5 as input *b*. The two operands and
sites 6 through 12 determine a selector, which can request zero, request
one or accept neither. The selector is a formula for the dynamics. No
lookup device is attached to the orbit. The
[finite table](../../../Rule30/LampLoopFlag.lean) indexes the seven
eastern cells with site 6 as the least significant bit.

The **next** NAND result is low exactly when *a* is zero and the
selector requests *b*. The alarm reports that comparison fourteen
ticks after the current instruction. For the middle instruction of a
guaranteed triple, its actual command *c* is the requested value.

| Site 2 | Site 5 | Gate at tick 15 | Alarm at tick 23 | Next start after tick 17 |
| --- | --- | --- | --- | ---: |
| 0 | *c* | `001` | yes | 33 |
| 0 | opposite of *c* | `001` | no | 25 |
| 1 | *c* | `001` | no | 25 |
| 1 | opposite of *c* | `001` | no | 25 |

The first row describes the unedited orbit. The other rows start
separate comparison copies at tick 9. The
[comparison proof](../../../Rule30/LampLoopCompare.lean) covers all
four settings for every high instruction. When the selector accepts
neither command, the next interval is short for both. The
[recurrence proof](../../../Rule30/LampLoopRun.lean) gives both
short and long intervals on the actual orbit. It does not assert that
each selector polarity occurs infinitely often on every input.

## Why the written data matters

Several independent comparisons isolate different parts of the calculation.

* **Register.** Reversing only site 1 at tick 8 leaves the other copy
  alone. One tick later this changes only the blank at site 2. The
  [comparison trajectory](../../../Rule30/LampLoopWire.lean) preserves
  the western clock and rejoins the legal register states at tick 16
  with prefix `11010` in place of `11001`. The next NAND inputs are
  `01` in place of `11`. This reversal temporarily breaks agreement of
  the copies. The proof checks the wall explicitly during that interval.
* **Data written by the first instruction.** With both copies intact,
  changing just one of sites 3 and 4 at tick 8 suffices to suppress the
  later alarm while keeping the middle instruction short. The
  [data proof](../../../Rule30/LampLoopData.lean) guarantees a suitable
  site. Which one works can depend on the row.
* **Actual changed data.** At least one of sites 3 through 5 changes
  between ticks 8 and 16. [Restoring any one](../../../Rule30/LampLoopFresh.lean)
  of those changed cells at tick 16 to its tick-8 value suppresses the
  alarm and advances the next start to tick 25. These diagnostics use
  legal enabled states and leave the register alone.
* **Write and reuse.** For either transfer value, call the captured bit
  *b*. Four ticks later site 4 receives *b* XOR a
  [function of five cells](../../../Rule30/LampLoopWrite.lean) at sites
  4 through 8 on the capture row. Flipping the capture changes both
  copies and the written data. Flipping only the written data keeps the
  selected date and [changes the field](../../../Rule30/LampLoopReuse.lean)
  on sites 3 through 6 at the next instruction. On a short branch it
  always changes the command. On a long branch the first three field
  cells can agree on the two copies. The
  [sharp example](../../../Rule30/LampLoopRead.lean) starts from positive
  word 115 and gives fields `0100` and `0101`.

## Why there is no deadline

The search prunes transient vertices in graphs of Rule 30 prefixes,
then adds a further eastern cell to each surviving prefix. It does this
separately for short instructions with command zero, short instructions
with command one and pairs of short instructions. The last surviving
vertices vanish at widths 34, 23 and 23. The
[three certificates](../../../Rule30/LampLoopRanks.lean) contain 3,176,
3,723 and 2,371 leaves after compression. The Lean kernel checks the
allowed ranks and all local transitions by the same descent argument
as [LampNand](../lamp_nand/README.md).

After locating two consecutive short instructions within 26 rounds,
move the pair forward until the first subsequent low transfer.
The [prior low-transfer bound](../../../Rule30/LampNandResult.lean)
allows at most 150 intervening quiet rounds. Thus the first round of
a short, short, long sequence is at most 175 rounds beyond any chosen
starting round. This reasoning finds a witness in the proof. The
detector itself simply checks every row for `000`.

## Replay and verification

Run from the repository root.

```sh
python -m research.general.lamp_loop.lamp_loop
python -m research.general.lamp_loop.lamp_loop --trial 0
python -m research.general.lamp_loop.lamp_loop --trial 5
python -m research.general.lamp_loop.loop_ranks --generate
python -m unittest tests.python.general.test_lamp_loop -v
lake build Rule30.LampLoopResult
```

The default replay uses the empty payload. The trial argument is a
round index. A trial first samples the unedited orbit, then runs
separate one- and two-cell comparisons. The rank script regenerates the
certificates and checks them against the stored Lean trees.
