# Reading the 010 Latch on an ordinary Rule 30 orbit

At every original command a physical register gives the head of an
eight-rule binary queue. A second register tracks a predicate of the
**currently generated suffix**. At the end of the original tape a
fixed spatial word reports this predicate every 524,288 ticks if true.
Otherwise it never appears. The theorem covers all raw ticks.

For a family of unbounded input lengths the predicate is equivalent
to the source reaching its terminal cycle. The same equivalence holds
for all 2,236,960 input words of lengths 5, 9, 13, 17 and 21. At
length 25 there is a counterexample outside the family. The compiler
implements the first tape pass and a summary of the generated suffix.
A full simulation of later tapes, or of the fixed universal eight-rule
program, remains open.

## The actual source

Use [Latch.table](../../../Rule30/DoubleRelayBobbinTrackLatchRules.lean) with
payload 010. The binary cyclic tag program starts in phase zero and
has the following eight appendants.

```
0  001000000000
1  000100000000
2  10000000
3  01000000
4  000000100000
5  001000000001000000100000000000100000
6  ε
7  ε
```

The original tape is [Weave.input](../../../Rule30/DoubleRelayBobbinWeave.lean)
of a word w. A zero becomes 10000000 and a one becomes 01000000.
Each command consumes a single binary bit. A high appends the entry
at the current phase. Both values advance the phase mod 8.

For nonempty input the tape never empties. [Latch.occurs and
Latch.periodic](../../../Rule30/DoubleRelayBobbinTrackLatchPulse.lean) make
the terminal condition concrete. Three highs at positions j, j+10
and j+20 in the stream of consumed bits constitute a `Triple`. Such
a triple occurs exactly when the compiled source machine reaches a
singleton. In that case it reaches a literal zero-letter state and
a triple recurs every forty commands.

## Literal installation

[Literal.install](../../../Rule30/TrackLyricLiteral.lean) uses the original
binary tape p unchanged. The initial eight-cell packet holds its first
bit at site 7 and a high at site 2. The western stock carries each
remaining input bit once, followed by an end marker and a periodic
tail. Its only gate is the same on every input, enabled at k mod 32
equal to 16. The fixed mask does not inspect the input. The initial
condition uses [Masked.plan and Masked.initial](../../../Rule30/TrackLyricMasked.lean)
and the existing [Positive circuit](../../../Rule30/PentaTollEastStrikeGridFifoPositive.lean).
Once loaded there are no edits or externally supplied commands.
Any extra finite eastern word u starting at site 8 is allowed for the
stationary observations.

Let B = 524288, N = 8 × length(w), and x be the installed row.
At tick Bk for any k < N, including k = 0, the following hold.

| Raw cell | Meaning in the eight-rule source just before command k |
| --- | --- |
| 7 | The current head bit. The phase is k mod 8. |
| 2 | Low exactly when a generated cell at offset 26 mod 48 is high. |

To locate those offsets in the source, drop the first N−k bits of the
queue, which are the unread original tape. Number the remaining bits
from zero. The test uses positions 26, 74, 122 and so on in this suffix.
[Literal.original](../../../Rule30/TrackLyricLiteral.lean) identifies the head,
phase and appendant. [Literal.register](../../../Rule30/TrackLyricLiteralEvery.lean)
proves the second identity even in the middle of a letter. No condition
on w is needed here.

Each consumed input letter produces one 12-bit record, whose only high
is at offset 2 or 3. Letter 4i+2 therefore has a high at 48i+26 exactly
when its first bit is high. That command occurs at 32i+16 and clears
the saved register. A partially processed letter with no record yet
could only be missing the offset-3 high after its first command.
[Literal.handed](../../../Rule30/TrackLyricLiteralSuffix.lean) proves that the
alarm tests the same property on the **entire** generated tape at
command N.

There is also a link to a later pass for lengths 4n+1. Slots 32i+16 and
32i+17 read the two actual heads reached again at commands
`20 × length(w) + 8(2i+1)` and the next command. These are phases 4
and 5. Phase 5 appends 36 bits just when the second head is high.
This follows from [Literal.generated](../../../Rule30/TrackLyricLiteral.lean)
and [Interval.pair](../../../Rule30/TrackLyricIntervalCommand.lean). The two
observations coincide in value. Their command numbers differ.

## Positive tests and all report dates

[LiteralAlarm](../../../Rule30/TrackLyricLiteralAlarm.lean) proves the three
observation laws. For inputs with a positive generated-suffix test,
the times in the last column with d = 0, 1, 2, … are all successful
starts. For a negative test none of them, or any other start, succeeds.

| Detector | Raw measurements | All positive starts |
| --- | --- | --- |
| `plate` | One fixed 118,695-bit word at sites −118687 through 7 | B(N+d)+69537 |
| `oneSite` | 18 readings at the fixed site −881 | B(N+d)+70515 |
| `oneBit` | A single high on the predetermined path below | B(N+d)+69556 |

For the [single-site detector](../../../Rule30/PentaTollEastStrikeGridSparse.lean)
test each possible start t. Require a low at t+486 and highs at
t+82+505i for i = 0 through 7. Repeat these nine requirements with
t replaced by t+113211. No phase reference is needed.

The [one-bit path](../watch/README.md) uses a blank eastern
continuation. Read −8 on residue 69556 mod B and t+8 otherwise.
The path is independent of all input data and all earlier readings.

## Which inputs have a source interpretation?

Let length(w) = 4n+1 with n ≥ 1. Select s = w[2], w[6], w[10], …
in zero-based notation. The unbounded family allows any word of the
form `s = 1^a 0^b 1^c`, including empty runs. All unselected letters
are free. The test on generated records succeeds iff b is positive.

[Interval.second and Interval.sweep](../../../Rule30/TrackLyricIntervalSource.lean)
derive the exact word after two complete machine sweeps. It is a
leading zero followed by 0100 for each selected one and 0 for each
selected zero. On the family it can be written as

```
(0010)^a  0^b  (0010)^c  0
```

[Interval.interval](../../../Rule30/TrackLyricIntervalCycle.lean) resolves all
positive b. If 4 divides b, two more sweeps replace b by b/4. If b
is odd the next two sweeps erase all highs. If b is 2 mod 4 the next
three do so. The resulting nonempty zero word converges to a singleton.
When b is zero the block returns after two sweeps and stays wider than
one forever. This proves exact equivalence to the source triple.

[Interval.small](../../../Rule30/TrackLyricIntervalLimit.lean) independently
covers every input at the five stated widths. A kernel reduction checks
the 62 possible nonempty selections of length at most five. Any such
selection with a zero reaches a singleton within six further sweeps.
For these widths and the unbounded family, [Literal.late](../../../Rule30/TrackLyricLiteralAlarm.lean)
allows a listener to start at any cutoff C. A later source triple is
equivalent to a plate at a time t with C ≤ t < max(C, BN) + B.

The first larger width has a genuine false report. Compare 25 zeros
with ten zeros, one, then fourteen zeros. The second selection is
001000, which has two zero intervals. The full source configurations
give these observations.

| Original word | First triple | First repeated state starts at | Period | Minimum binary tape length |
| --- | ---: | ---: | ---: | ---: |
| 00000 | 190 | 195 | 40 | 6 |
| 00100 | none | 0 | 184 | 24 |
| 25 zeros | 1040 | 1015 | 40 | 6 |
| 10 zeros, one, 14 zeros | none | 979 | 184 | 24 |

[Literal.alias](../../../Rule30/TrackLyricLiteralAlarm.lean) proves both
25-letter inputs have identical plate reports for **all** times,
including startup, although exactly one has a triple. Repeated alarms
or the gaps between them cannot distinguish these two inputs.

## Replays

```
python -m research track_lyric_literal 00000 00100 --count 43
python -m research track_lyric_literal 00000 00100 --count 43 --edges
python -m research track_lyric_literal 00000 --count 41 --raw
python -m research track_lyric_interval 0000000000100000000000000
python -m unittest discover -s tests -p 'test_track_lyric*.py'
```

The default audit follows the literal cyclic tag system through a
repeated configuration, then checks every triple start including those
crossing the cycle boundary. It separately verifies the physical slot
predictions. The literal source control words differ only in letter 2.
For 00000 the predicted spatial plates start at 21,041,057, 21,565,345
and 22,089,633. For 00100 there are none.

The `--edges` replay checked all 13 distinct one-slot transitions for
these two 43-slot controls. Each check used an exact Rule 30 cone with a blank eastern continuation beyond the
packet. This is a finite check of local transitions. The Lean proof
covers composition and arbitrary eastern data. The more expensive
`--raw` option carries every evolving eastern cell needed by the
specified horizon between physical slots.

## A shorter control experiment

[Interval.mount](../../../Rule30/TrackLyricIntervalAlarm.lean) offers a second
installation. Replace abcd by `0a0b(!c)d` and the final letter z by
`0z`. This code is [injective](../../../Rule30/TrackLyricIntervalCode.lean).
A fixed alternating gate on the shorter tape has the same terminal
criterion. In the date formulas above replace N by 6n+2.

```
python -m research track_lyric_interval 00000 --raw
python -m research track_lyric_interval 00100 --raw
```

Both nine-slot physical controls were replayed with the exact eastern
cone through tick 4,718,592. They checked the spatial plate, contact
pin, returned packet and both vertical words in each slot. For 00000
the padded tape is 00001000. Only the ninth slot reports, at plate
time 4,263,841. For 00100 the padded tape is 00000000 and all nine
slots are quiet.

For a different eight-rule system with a much smaller spatial listener,
see [Copper Lyre](../chase/README.md). For open questions about the
universal encoding, see [the sender](../sender/README.md).
