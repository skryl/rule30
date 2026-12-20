# The first cold count that can carry arbitrary source data

For the eight-rule payload `0101`, each useful bit b initially
represents 2^d copies of `0b`. Call a zero cold, and write c for the
number of cold bits. Every nonempty input with **c ≤ 4^d** halts
exactly when c is positive. The fixed-site [alarm](bell.md) has this
same criterion on ordinary Rule 30 runs.

The guarantee is sharp for every d ≥ 1. At c = 4^d + 1 the source
can grow forever. In fact, while keeping that exact cold count,
there is room to load **any target tape of this same program** if
d is chosen from its length. Some of these targets halt, others
grow. Since all these inputs contain zeros, the old alarm rings
for both outcomes.

This is a compiler within a particular cyclic tag program. It gives
no claim of universal computational power. The proof about Rule 30
in this note covers the input sites and repeated physical data
signals. It does not identify every intermediate tape or an exact
alarm for these boundary cases.

## Why the count bound works

After d+1 turns each cold bit leaves a single zero. Each live bit
has grown to 2^(2d+1) copies of `01`. Ignore those blocks temporarily,
keeping a record of the number of times their repeat counts can
be halved exactly.

A segment of 2m identical pairs never changes the scanning bit.
The selection either copies m new pairs of equal symbols or
produces 4m copies of `01`. Ignoring such a segment everywhere
therefore preserves the carries and the fate of every singleton,
at a cost of one power of two per sweep.

The singletons alone start with the packed zero-queue value
J = 2c − 1. When c is positive this shifts right to zero in
floor(log₂ J) + 1 sweeps. That is at most 2d+1 for c ≤ 4^d.
The last sweep starts high, so every surviving repeated pair now
begins with zero. The next low sweep erases every one. The resulting
zero queue drains by [right shifts](second.md). For c = 0 the
tape is a nonempty run of aligned `01` pairs, which doubles forever.

[Block invariant](../../../Rule30/TrackSpoolSkeleton.lean) ·
[All populations through 4^d](../../../Rule30/TrackSpoolSkeletonRun.lean) ·
[Joint alarm result](../../../Rule30/TrackSpoolBellMany.lean)

## Crossing the bound

Put m = 2^(2d−1), so c = 2m + 1. After the first dependent
sweep the surviving cold bits contribute exactly m singleton
zeros and all live contributions have length divisible by 4m.
The next low sweeps followed by a high substitution select sites

```text
2m, 6m, 10m, 14m, …     (zero-based)
```

Each group has an offset of at most m from earlier singleton
writes. That leaves every sampled site strictly inside its
group. A single live site at an odd cold count contributes one
zero. An island of n live sites between two cold markers can
instead supply 4n equal sampled bits. The earlier offset determines
which bit. A sampled zero becomes `0`, a sampled one becomes
`0101`.

[Sampling identity](../../../Rule30/TrackSpoolEdge.lean) ·
[Variable-size tokens](../../../Rule30/TrackSpoolEdgeTokens.lean) ·
[Fixed-size components](../../../Rule30/TrackSpoolEdgeBlocks.lean)

## A fixed layout for arbitrary targets

Choose a target phase 0 or 4 and a binary tail v of length n.
Take d ≥ 1 with n < 4^(d−1). Start with `000` and fifteen ones.
For each bit of v in order use one 21-site cell.

| Bit | Useful input cell | Intermediate 32 letters |
| --- | --- | --- |
| 0 | `111111111101111100011` | 32 zeros |
| 1 | `111111111111111100010` | 16 zeros followed by eight `01` pairs |

Append seventeen ones for phase 0 or one for phase 4, then
4^d − 2 − 4n zeros. The cells agree everywhere except offsets
10 and 20, whose values are b and its complement. Launch width,
cold count, and number of whole turns depend only on the dimensions
and phase. The number of individual cyclic-tag commands can vary
with the input.

After **3d+3** turns the tape consists of fifteen zeros, the
32-letter groups above, and the final seventeen or one zeros.
The phase is zero. The fifth thinning samples every 32nd letter.
The first sample is zero. Each remaining sample falls on the
second bit of a cell's last sixteen letters. The resulting tape
is exactly `0` followed by v, with the prescribed phase.

At turn **3d+8** the source configurations coincide, so all future
literal commands coincide. Either leading bit has the same halting
behavior. Low thinnings preserve its position until a high sweep
discards it. The separate variable-size token construction already
loads the growing pair with exactly 4^d + 1 colds for every d ≥ 1.

[Five thinnings](../../../Rule30/TrackSpoolEdgeDecode.lean) ·
[Fixed layout](../../../Rule30/TrackSpoolEdgeFixed.lean) ·
[Every later command and sharpness](../../../Rule30/TrackSpoolEdgeRun.lean)

## Rule 30 sites and replay

On the [plain period-five board](second.md), tail bit j controls
only useful positions 28+21j and 38+21j. At the panel after
the first position, state D means one and state E means zero.
The physical sites at offsets 7, 0, 8 and 1 are respectively
the bit, its complement, constant one and constant zero. These
four signals recur across the panel at every scheduled return.

```sh
lake build Rule30.TrackSpoolEdgeRails Rule30.TrackSpoolBellMany
python3 -m research.track.spool.edge 101 --phase 4 --literal
python3 -m unittest tests.python.track.test_track_spool_edge
```

This example takes d = 2. Its 84 useful symbols contain 17
zeros. At turn 14, after 376,544 literal commands, the target
is `0101` at phase 4. The replay separately checks the physical
panels by inverse scanning. Literal mode scans three copies of
each repeated panel. It does not simulate the immense return
date tick by tick.

[Physical sites](../../../Rule30/TrackSpoolEdgeRails.lean) ·
[Replay](edge.py) · [Tests](../../../tests/python/track/test_track_spool_edge.py)
