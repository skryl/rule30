# One bit travels west indefinitely

Two initial rows differ only at site 3. After **every** 26 ticks
the bit has moved 13 sites west. The new station is ready for the
next handoff. Both inputs use the same eventually periodic western
tape and a blank eastern exterior.

For every natural k and either input b,
[March.journey](../../../Rule30/MovingReelMarchRun.lean) proves

```text
Rule30(seed b, time 26k, site 3 − 13k) = b
```

The installation never takes k as an input. An ordinary Rule 30
orbit generates all the copies, with no supplied future commands.

## The handoff

Take the origin of the current station as zero. Packed words list
sites in increasing order, low bit first.

| Relative sites | Low token | High token |
| --- | --- | --- |
| −13 through −1 | `0x87` | `0x87` |
| 0 through 6 initially | `0x52` | `0x5a` |
| −13 through −7 after 26 ticks | `0x52` | `0x4a` |

The high token only requires the first four bits `0xa`. The low
token requires all seven bits. The [strip proof](../../../Rule30/MovingReelMarch.lean)
checks both choices for the bit entering from the east at every
tick. It restores a full seven-bit token on either outcome.

The entire western field through site −14 is also restored,
translated by 13 cells. This matters because the next operation
requires all the lower cells, including future inputs to the
station. The [column proof](../../../Rule30/MovingReelMarchColumn.lean)
constructs that field once. At the boundary the 26-bit trace is
`0x3563e54`. The neighboring trace is constrained by `0x800023`
only when the boundary bit is low. The two runs agree throughout
the west for the entire trip.

A distinct [diagnostic](../../../Rule30/MovingReelMarchEdit.lean) changes
only the low token's data site at any chosen handoff. Every later
station then reads high. This rules out a future tape of preselected
answers. The two ordinary trajectories use no edits.

## Why the western tape is periodic

Inverting a time column uses its two eastern neighbors in space
and the prescribed bit at the end of the period. That last bit
comes from the initial row 13 sites farther east, which has already
been constructed. Translation of the resulting half-row implies
eventual spatial periodicity by [left permutivity](../../../Rule30/PacketSpatial.lean).
[March.leftExterior](../../../Rule30/MovingReelMarchRun.lean) bounds the
transient plus period by `2^52`. The separate numerical check
finds a repeating column state after 370,517 transient columns
with period 7,611,344. That smaller period is replay evidence.

## Scope and replay

This is unbounded transport of **one** reusable data bit. A general
queue would have to supply successive independent bits and operations.
The station moves, so a fixed alarm still needs a receiver.

```sh
lake build Rule30.MovingReelMarchEdit
python3 -m research moving_reel_march 1 512 --period
python3 -m research moving_reel_march 0 42 --edit 17
python3 -m unittest discover -s tests -p test_moving_reel_march.py
```

The finite replay generates the exact required light cone of the
same infinite seed. Its transfer count only sets the length of the
check. The Lean induction proves all transfers.
