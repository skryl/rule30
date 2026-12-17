# Three early interventions permanently silence the detector

Start with the positive [Lane](../lane/README.md)
installation at period 18 and any number n of extra stations.
Its first 01 at sites 0 and 1 is at tick 8297001 + 129 n.
In each of the following **separate** diagnostic runs, replace
the indicated 1 by a 0 once. Leave all other cells unchanged,
then resume ordinary Rule 30.

| Event | Tick | Site | First difference at 63810 relative to b | Locked station relative to b | Phase | Eleven-bit word |
| --- | --- | --- | --- | --- | --- | --- |
| Original moving head | 0 | q + 17 | −77032 | −77039 | 7 | 1959 |
| Generated 1 just written | 6930 | q + 7 + 6930 | −68544 | −68552 | 8 | 1208 |
| Same 1 consumed after the pass | 7362 | q + 7 + 7362 | −68095 | −68101 | 10 | 212 |

All three edits turn the child at tick 63810 into a 0, exclude
every marked parse there with the original reader and prevent
**every future alarm**. The detector sites are out of reach
before the edit and through tick 63810. At that tick the
edited western front has already entered the closed set for
its phase. The proof needs no constraint on the cells east
of the eleven-bit word. The replay also locates the first
difference within that word.

The middle intervention is at the actual end of the first
append. The raw reader sees 01 then, while the hypothetical
zero write at tick 4626 would have given 00. The edit changes
one cell to the value from this comparison. It precedes the
deletion of the leading 0 and the second write. The original
input cell at q + 2 T remains a separate position.

## How the large cones are checked

`WatchHeadCanalLaneStrip` proposes the low 127620 cells of
one 255240-cell interval. Its high half is the 21-bit word
and the repeating carrier. The kernel checks a forward run
of 63810 ticks and verifies that the entire low target is the
prescribed wall with its twelve-bit cap. A wrong proposed
preimage would have a rightmost difference in the low half.
Rule 30 would preserve that difference on the right-moving ray
up to the target, a contradiction. This identifies the actual
trajectory without evaluating the full inverse in the kernel.

The same interval supplies the three edited cones. To keep
memory bounded, `WatchHeadCanalLaneSlice` proposes intermediate
numerals at most 1024 ticks apart. Each step between numerals
is checked by kernel reduction of packed Rule 30. A composition
theorem certifies the whole cone. The elaborator contributes
numerals only. No native execution is trusted for a proof.

Import `Rule30.WatchHeadCanalLaneEarly`. The result is
`Sentry.Canal.Lane.early`. The supporting theorems include
`receipt`, `removeIssue`, `Slice.recover`, `Slice.common`,
`Slice.headLock`, `Slice.birthLock` and `Slice.parentLock`.
The moving reader and missing-child conclusions extend to
every stretched period. The three physical silence conclusions
here use period 18, with unbounded western distance. They do
not remove the prepared strip or add further candidate times.

Run `make orbit_fast preload_fast` and
`python -m research watch_head_canal_lane_early --rebuild` to recover
the proposed numeral independently and replay the four cones.
Without `--rebuild` the replay uses the proposed numeral
directly.
