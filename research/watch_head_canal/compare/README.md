# Compare two positions with just two changed cells

Take a single periodic Rule 30 background. Change one cell to encode
a natural number m. Change a second cell independently to encode n.
Then let Rule 30 run by itself. The **same detector watches for 01 at
sites 0 and 1 on every tick**, starting at zero. It needs no clock,
moving observer, closing signal, or bound on the input positions.

The three installations below differ only in which residues hold
those two defects. Write k for min(m,n). This minimum appears in
the **proof** of the time, and nowhere in the choice of input sites.

| Operation | Flip for m | Flip for n | First report if true | Computed bit |
| --- | ---: | ---: | ---: | --- |
| m = n | 533m + 47 | 533n + 58 | 154 + 1,677k | Site 533k + 41 at tick 46 |
| m ≠ n | 533m + 25 | 533n + 32 | 115 + 1,677k | Site 533k + 19 at tick 61 |
| m > n | 533m + 55 | 533n + 61 | 206 + 1,677k | Site 533k + 15 at tick 151 |

A false result means **permanent silence**. In all three cases the
computed bit is low exactly when the comparison is true. In a separate
diagnostic, setting that cell to zero makes the detector report.
Setting it to one prevents every report. This works for either
ordering and equality. The ordinary run never uses that intervention.

For example, m = n = 8 in the equality layout gives a low at site
4,305 after 46 ticks. The local packet appears on tick 154. Thirteen
stations per spatial period transfer it to the origin on tick 13,570.
Moving either defect to the next period instead leaves the detector
silent forever.

## Why a distant input cannot change an earlier decision

The background repeats the [Canal](../overview/README.md) medium
on **both** sides. Its 533 cells in increasing order from site 1
are the low bits first of [slab](../../../Rule30/WatchHeadCanalCompare.lean).
Every earlier period is intact. The first occupied period holds
either the m defect only, the n defect only, or both.

[The geometric proof](../../../Rule30/WatchHeadCanalCompareGeometry.lean)
identifies that period. [Nine finite checks](../../../Rule30/WatchHeadCanalCompareTable.lean)
give both trajectories, ordinary and diagnostic. In each case
the local calculation finishes in at most 312 ticks and needs at
most sixteen more sites. The [light-cone argument](../../../Rule30/WatchHeadCanalCompareCone.lean)
therefore permits an arbitrary continuation beyond the period.
A positive sends the 16-site packet 0xADB. A negative reaches a
closed set of eleven-site prefixes. Ordinary steps alone carry
the packet 41 sites west every 129 ticks or keep the detector
quiet forever.

## Which part of a cyclic tag program does this handle?

The [six-phase Rise table](../../compass_bell/crest_rise/README.md) runs on
encodings of signed walks. The inequality layout gives the correct
stationary verdict for **every such walk**. Place the first defect
using the count of up-steps, the second using the count of down-steps.
The encoder never subtracts or compares those counts. The physical
row has a fixed repeating exterior and only two changed sites.

The language is nonregular on the original source tapes. The position
encoding does substantial work. A finite automaton reading the
encoded spatial word could distinguish which defect comes first and
whether both lie in one period. The row for an up-step then a down-step
is exactly the row for a down-step then an up-step. This supplies a
halt predicate for that family. It does not implement its evolving
tape, certify a later generated head, or prove universality.

## Reproduce the experiment

```sh
python -m research watch_head_canal_compare eq 8 8
python -m research watch_head_canal_compare eq 8 8 --edit
python -m research watch_head_canal_compare ne 2 71
python -m research watch_head_canal_compare gt 5 3
python -m unittest discover -s tests -p 'test_watch_head_canal_compare.py'
lake build Rule30.WatchHeadCanalCompareRise
```

The replay samples every detector tick in a finite window and
checks the live bit and the packet or lock. Permanent silence and
all separations are proved in Lean. In namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare`,
see [recognized and reports](../../../Rule30/WatchHeadCanalCompareReport.lean),
[computed and controls](../../../Rule30/WatchHeadCanalCompareControl.lean),
[installed](../../../Rule30/WatchHeadCanalCompareCode.lean) and
[riseAlarm, riseLanguage, riseLong and forgets](../../../Rule30/WatchHeadCanalCompareRise.lean).

## Can two histories meet?

For the greater-than layout, [unique](../../../Rule30/WatchHeadCanalCompareUnique.lean)
says that the full row fixes m, n and the elapsed tick through the
first report. This holds forever on each negative trajectory. It is
a statement about the whole bi-infinite configuration. It supplies
no local decoder for these three numbers.

1. Rightmost differences travel at unit speed. The unmodified
   medium itself shifts 41 sites east per tick. Cancelling the
   common duration of two histories reduces a putative collision to
   a later row that is itself a fresh input.
2. On two negative histories a nonzero elapsed time to a fresh row
   must be at least 533 ticks, by the rightmost changed site. Yet
   the first occupied period locks by tick 260. Its eleven protected
   bits differ from the fresh background at every phase thereafter.
3. On positive histories, equality of remaining time to the first
   alarm would require a shift of 1,677 ticks per period. At exactly
   that shift a travelling packet is 52 ticks into a 129-tick transfer.
   The [intermediate prefix](../../../Rule30/WatchHeadCanalCompareBadge.lean)
   forces a zero at offset 60 in the new candidate period.
   Every fresh row has a one there.

No part of this proof requests an edit or a check at a special
tick to operate the detector. The intervening rows in the proof
establish uniqueness. The observable halt signal remains 01 at
sites 0 and 1.
