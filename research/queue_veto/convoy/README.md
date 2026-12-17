# A generated control bit determines which Siren test passes

Every selected test reads the same three positions, starting at
the second one of a generated 0110. On one input, arbitrarily many
earlier tests see 101 and block the pulse. A later test sees 100
and passes it. On the other input the original queue operates
forever, each test sees 001 and the fixed station stays quiet.

[Lean proves](../../../Rule30/QueueVetoConvoyResult.lean) the exact alarm
equivalence for these two families, with **one program** and a
**one-bit difference between the equal-length source words**.
The initial physical rows can differ at many cells.

Compared to [Delivery](../delivery/README.md), the selected offset
is now constant. A symbol written by the queue determines the
change. The installer takes no separate arguments for the expected
pulse and control. The slot still requires the actual launch date,
which the encoder computes from closed formulas for the two input
families. Each selected test gets a distinct local gate, and only
the last has a guaranteed route to the fixed station. An unbounded
sequence of opportunities without a prepared list remains open.

## Where the bit comes from

The source is a [twelve-rule tag system](../../../Rule30/QueueVetoConvoyCode.lean).
Let A = 101000000000 and Z = 100000010000. On a one, the rules at
phases 2 through 7 append 1, A, Z, 000000, Z and 0, respectively.
All other rules append the empty word. Phase zero is marked.

Choose n ≥ 0 and M = 12(n+1). The two inputs are

```
00000b000000  (000100000000)^M  000010000000
```

The first pass produces A^M Z when b = 0. A generated one then
meets phase zero and triggers [Siren](../../compass/siren/README.md). In the
compiled queue, each A produces a flag followed by ordinary one.
Z produces a flag followed by ordinary zero. Both symbols of each
pair come from the queue's own writes.

When b = 1 the first pass inserts six zeroes before the very same
A^M Z. That shift moves each intended mark to phase six, which
writes Z. The queue reaches an exactly recurring word and never
triggers. The [alignment proof](../../../Rule30/QueueVetoConvoyScan.lean)
and [liveness proof](../../../Rule30/QueueVetoConvoyLegal.lean) cover every
n and the entire infinite execution.

## Physical test

At compiled command i = 1298 + 1152n + 96j for j from zero
through n+1, the three successive raw taps have ranks i+1, i+2,
i+3. The [queue formulas](../../../Rule30/QueueVetoConvoySource.lean)
include all replies already appended during this sequence.

| Input and test | Flag bit | Trailer | Following data bit | Outcome |
| --- | ---: | ---: | ---: | --- |
| b = 0, j ≤ n | 1 | 0 | 1 | Block |
| b = 0, j = n+1 | 1 | 0 | 0 | Send |
| b = 1, all j | 0 | 0 | 1 | Block |

The [gate](../../../Rule30/QueueVetoConvoySlot.lean) calibrates the first
tap low at the candidate age for the zero head. It leaves an open
strip below it and calibrates the third tap low at the candidate age
for the observed head followed by 00. The actual launch age
determines the two operands. In particular,

* Changing the selected tick by a half-period of the third tap
  [reverses its value](../../../Rule30/QueueVetoConvoyCommon.lean) and leaves
  the initial row from that tap eastward exactly the same.
* For every candidate continuation of the observed head and zero
  trailer, the [flight corridor](../../../Rule30/QueueVetoConvoyBand.lean)
  is the same. The incoming flag travels through the intervening
  blank rays while the third tap retains the candidate data bit.
  Even at the meeting, changing this one cell excludes every
  continuation with the old three-symbol prefix. These candidate
  rows express the Binary encoding law. Only actual selected
  launches are promised the gate stock farther west.

The header contains 276 bits and the stride is 13 × 2^146.
All selected launches have the [unique parse and duration](../../../Rule30/QueueVetoConvoyCommand.lean)
of a real queue command. Each local 72-tick response finishes
before the next command. On every earlier flag, changing just the
third tap at impact in a diagnostic copy produces 01 with the full
0x0adb packet where the ordinary run stays silent. With 96 commands
between selected launches the [spacing bound](../stride/README.md)
leaves at least 187 rays between the third tap and the next selected
head. This preserves the earlier contacts on one orbit.

## Exact stationary alarm

The [encoder](../../../Rule30/QueueVetoConvoyEncode.lean) uses a common patch
interval, the 533-site Canal wall to the west and zeros to the east.
It watches sites zero and one for 01 on every tick. A break in the
13-tick heartbeat at site zero is equivalent. For b = 0 the first
report is at D + 72 + 129(D+1), where D is the final gate's output
tick. For b = 1 no report occurs.

The [two-site diagnostic](../../../Rule30/QueueVetoConvoyVeto.lean) flips
the flag tap at launch, the data tap at impact, both or neither.
On b = 0 either individual change suppresses all reports forever.
On b = 1 only changing both produces a report. The ordinary runs
are autonomous and involve no changes.

## Checks

```sh
lake build Rule30.QueueVetoConvoyResult
make orbit_fast
python3 -m unittest discover -s tests -p test_queue_veto_convoy.py
python3 -m research queue_veto_convoy --n 0 --backend avx512
```

The [independent replay](queue_veto_convoy.py) compares the source
and compiled simulation to the exact launch formulas. At n = 0 the
positive launch dates already require 1,556 and 1,804 bits.

The short physical test uses an isolated seven-bit eastern header
and true ranks 3, 4 and 5. It omits the tag program. The first and
third raw taps are five or nine sites apart depending on the head.
For all four operand combinations it checks the actual spatial
ranks, nominal low calibrations, raw values and first report through
15 ticks past the proposed date, in all four diagnostic settings.
The 100 test first reports at tick 11,901 with no changes. The
long schedule and infinite silence claims come from Lean.
