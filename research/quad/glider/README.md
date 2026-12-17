# A computed pulse passes through arbitrarily many records

Two independent inputs compute q = a AND b. If q is 1, a four-cell
marker travels through a tape of stored bits. On **each** record it
controls a write, copies the new value, and produces a gated readout.
The marker is regenerated at the next record. The entire unread tape
continues its usual motion until the marker reaches it.

This is a uniform scan with no prescribed end. An arbitrary finite
input between two fixed periodic backgrounds supplies the controls
and a finite string of bits followed by zeros. Every operation happens
on the original Rule 30 orbit.

## Replay

```sh
make orbit_fast
python3 -m research quad_glider 10100110 --inputs 11
python3 -m research quad_glider 10100110 --inputs 10
python3 -m research quad_glider --check
```

The [encoder](quad_glider.py) lists bits in encounter order. Inputs
11 give the original string on the report stream. The other three
settings give zeros. With `--higher 101` three further records cycle
independently on the right, including during the scan.

| Record | Report tick | Physical site | Report for 11 | Report for 10 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 396 | 139 | 1 | 0 |
| 1 | 786 | 6 | 0 | 0 |
| 2 | 1,176 | −127 | 1 | 0 |
| 3 | 1,566 | −260 | 0 | 0 |

## What happens at a record

Write d for its stored bit and i for its index, starting at zero.
The signal travels 133 physical sites left every 390 ticks.

| Tick | Site | Value |
| --- | --- | --- |
| 210 + 390i | 211 − 133i | NOT q |
| 210 + 390i | −46 − 133i | d |
| 392 + 390i | 136 − 133i | d XOR q |
| 393 + 390i | 135 − 133i | d XOR q |
| 396 + 390i | 139 − 133i | q AND d |

In coordinates moving one site right per tick, a record is 523
cells wide. Its offset 267 starts with d. At relative tick 181 the
three sites starting there are NOT d, 0, NOT q. Rule 30 therefore
writes d XOR q at that same offset. The two sites just to its left
are now zero. One tick later the write is copied to offset 265.
The [tests](../../../tests/python/quad/test_quad_glider.py) include a separate diagnostic
that flips the write and changes the copy. Every other replay runs
without cell replacements.

At relative tick 390 the four input cells of the next operation read
`0010` in increasing site order on the enabled branch. The same signal
suffices to continue even with an arbitrary right continuation. On
the inactive branch the regular boundary signal persists forever.
A second literal in each unread record alternates between d and its
complement on the 23-tick phases.

## Construction and proof

Both the tape and the trigger use the temporal paths of the
[hidden bank](../hidden/README.md). The trigger has 510 cells. Its first
input changes sites below 268 and its second input changes sites at
or above 270. Sites 19 and 270 hold the two bits literally. Three
settings return to their original trigger after 46 ticks. The fourth
releases the marker at tick 210. Until then all four give the same
signal to the tape.

The two 523-cell records are built from the 13-cell path D and the
242-cell path A. In encounter order they use DADAD or DAADD. The
arrival times of the parts differ. The first takes 9, 172, 12, 185
and 12 ticks. The second takes 9, 172, 178, 19 and 12. They agree on
the total of 390. An initial phase offset of 24 per record prepares
each one for its visit. The left background repeats after 23 records,
or 12,029 cells. The right background repeats after 372 cells.

In the moving coordinates a direct light cone for 390 ticks would
need 780 extra bits. Instead the proof advances in small groups of
ticks. If n sites are known, after t ticks the leading n−2t sites
follow immediately. Retaining k more sites only requires comparing
the final 2t known sites against all possible k-bit continuations.
The Lean kernel checks these comparisons as well as every two-site
signal presented to the adjoining tape. Induction advances the
complete unread suffix at every tick of every visit.

Every fixed finite prefix of the passed tape eventually returns to
its original state. A sufficient period down to the beginning of
record i is 46 × 2^(510 + 523(i+1)). This follows from the triangular
evolution and is a very large upper bound. The replays check the
forward scan. Lean proves the return and the unbounded continuation.

**Remaining limitation.** The moving output above is sampled at
specified phases. The incoming pulse carries the initial conjunction
on every visit. A changed bit is used immediately for the copy.
There is no proof that a later sweep reads a retained modified word
and selects a new command. That would require an invariant through
the used records as well as through the unread ones.

## Lean verification

Import `Rule30.Quad.GliderRun`. Names are relative to
`Rule30.Quad.Glider`.

| Module | Results |
| --- | --- |
| [GliderCone](../../../Rule30/Quad/GliderCone.lean) | `extend` and `verified` check transfer against arbitrary continuations. |
| [GliderTile](../../../Rule30/Quad/GliderTile.lean) | `marks`, `literal`, `seam`, `advance` and `idle` describe the periodic encodings. |
| [GliderPass](../../../Rule30/Quad/GliderPass.lean) | `pass` and `cross` verify the active and inactive routes. |
| [GliderRead](../../../Rule30/Quad/GliderRead.lean) | `event` proves the controlled write, copy, report and next marker. |
| [GliderTrigger](../../../Rule30/Quad/GliderTrigger.lean) | `disjoint`, `Start.launch` and `Start.retained` cover the two independent inputs and the upper bank. |
| [GliderLine](../../../Rule30/Quad/GliderLine.lean) | `prepared`, `encoded`, `separate`, `tails` and `Tape.process` cover the whole tape. |
| [GliderRun](../../../Rule30/Quad/GliderRun.lean) | `orbit`, `visits`, `signal`, `physical`, `exists_report` and `Start.returns` hold at every depth. |
