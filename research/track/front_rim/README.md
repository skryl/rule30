# How many cells of the 22-tick gate can really return?

The [compactness construction](../../coupler/compact/README.md) gives a repeating
gate with a free eastern input each tick. If the input and its neighbors
must evolve under Rule 30, the length of the returning strip changes.
Both launch phases of that construction have exact bounds.

| Fixed initial data starting at site a | Longest prefix restored at tick 22 |
| --- | ---: |
| First 198 cells of phase 0, one arbitrary external input per tick | 199 |
| First 198 cells of phase 0, autonomous | 191 |
| First 198 cells of phase 11, autonomous | 196 |
| First 191 cells of phase 0, autonomous | At least 197 |

The west of a starts in phase 2 of the periodic Flare background.
In every positive example the whole western half returns and the
four gate cells read `0101` at ticks 0, 11 and 22. Each autonomous
example uses a finite patch and can have an all-zero east. The first
row of the table counts internal cells only. Its 200th site is supplied
externally, so repeating that chart does not establish an autonomous
cycle.

## Where the discrepancy comes from

Each extra site of the strip must obey a new Rule 30 equation at every
tick. The [extension](../../../Rule30/TrackFrontRimResult.lean) treats the old
external site as the 199th internal cell. The time word `0x1048b2`
on the new eastern boundary makes all 22 updates correct, earliest bit
first. [The upper bound](../../../Rule30/TrackFrontRimLoop.lean) shows that no
choice of the last two initial bits or any external time word suffices
at width 200. Only the first 198 initial cells are held fixed.

[The autonomous bound](../../../Rule30/TrackFrontRimBound.lean) uses just
44 known cells at offsets 154 through 197. Append four unknown cells.
Keep all possible words. At each tick, drop the first cell and allow
either value of the new eastern neighbor. This includes every genuine
continuation. After 22 steps, no resulting word at offset 176 matches
the next 16 original cells of phase 0, or the next 21 of phase 11
in the corresponding calculation. Lean checks the [finite sets](../../../Rule30/TrackFrontRim.lean)
in the kernel and proves the inclusion for arbitrary rows.

[Sharpness](../../../Rule30/TrackFrontRimResult.lean) follows by placing
respectively 2 and 14, low bit first, after the two 198-cell seeds.
A [different example](../../../Rule30/TrackFrontRimReturn.lean) complements
exactly the final seven of the 198 phase-0 cells and supplies another
21 bits. It restores 197 cells. The [independent tests](../../../tests/python/track/test_track_front_rim.py)
compare the finite sets with a full-width calculation and replay the
three physical seeds with three different periodic exteriors.

## What this leaves open

These are bounds for specified initial prefixes. Neither a different
prefix nor a longer return period is excluded. After one return the
sites supplying the next reload may have changed. The [half-line
problem](../../coupler/drive/README.md) asks whether they can keep working
indefinitely. A state-dependent delivery from the general queue would
still have to produce the first genuine alarm and stay quiet on every
live computation.
