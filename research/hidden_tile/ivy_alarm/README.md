# One stationary word for an unbounded chain of generated children

The [Ivy return](../ivy/README.md) can report each actual
occupied launch at **site 0**. Look at every tick, starting
at zero. The same 42,165-bit vertical word works for arbitrary
sequences of two-bit maps. A match is equivalent to an occupied
raw child, and its starting time identifies exactly which one.

Import `Rule30.HiddenTileIvyAlarm`. The namespace is
`Rule30.HiddenTile.Ivy`. The [forever theorem](../../../Rule30/HiddenTileIvyAlarm.lean)
gives one finite patch between periodic tails, with a choice
of four initial states. On input 10 it sees 110 repeated forever.
A single flip of any occupied child removes its report and
changes infinitely many later reports. The same is true for
the corresponding writer. Each diagnostic run changes one
reached cell once, then continues with Rule 30 alone.

## A fixed clock for two physical inputs

Let T = 194945k. All sites in the table are absolute, following
the translation in [Site](../../../Rule30/HiddenTileIvySite.lean).

| Tick | Site | Observation |
| ---: | ---: | --- |
| T | 16860 and 16863 | Current packet bits |
| T + 15977 | 1611 through 1842 | Complete 232-cell raw input |
| T + 15977 | 1640 | Writer |
| T + 15983 | | Empty launch on zero |
| T + 16075 | 1733 | Generated child on one, zero on a miss |
| T + 24470 | 0 | First bit of the word for this launch, if occupied |
| T + 24483 | 0 | The actual occupied-child bit |
| T + 66634 | 0 | Last bit of the word, if occupied |

The same [Spruce clock](../spruce/README.md) reads a singleton
under (1, ε), with phase 1 marked. For a sequence r of binary
Boolean functions use the maps `Twig.compile r`. Writing c[k]
for the child sample gives

    c[k+2] = r[k+1](c[k+1], c[k])

[Ready.chain](../../../Rule30/HiddenTileIvyAlarm.lean) includes the actual
next writer and its entire raw aperture. [Ready.column](../../../Rule30/HiddenTileIvyAlarm.lean)
links the physical child sample to its stationary copy. For any
ultimately periodic map sequence, [stationary](../../../Rule30/HiddenTileIvySite.lean)
supplies a finite patch with common exteriors for the four starting
pairs. More general map sequences can need an infinite western program.

## Why the word works without an external phase

At site 0 let local time u start at tick T + 24452. On the full
interval 0 ≤ u ≤ 153000, begin with the period-101 trace

    Compass.bit(17 + 10u).

[Wave](../../../Rule30/HiddenTileIvyWave.lean) and [Event](../../../Rule30/HiddenTileIvyEvent.lean)
prove that the actual trace inverts exactly the following samples.

| Current pair | Inverted positions |
| --- | --- |
| 00 | 5, 7, 9, 10, 18, 65, 164 |
| 01 | 5, 7, 9, 10, 18, 65 |
| 10 or 11 | 5, 7, 9, 10, 18, 31 |

The fixed word at offsets 0 through 42164 is therefore
`Compass.bit(197 + 10a)` inverted at offsets 0 and 13 only.
Both occupied states contain this word at u = 18. To prove that
all matches come from exactly those states, call a sample a jump
if it differs from the sample 101 ticks later. A match has jumps
at offsets 0 and 13 followed by 42,050 comparisons without a jump.

[Decode](../../../Rule30/HiddenTileIvyDecode.lean) shows that the second jump
must have u between 19 and 152899 in some turn. A candidate in
a gap would meet the compulsory jump at 5 in the next interval.
An earlier candidate would meet the jump at 31 or 65. In the
certified range the two jumps 13 apart force u = 31 and an
occupied launch. No assumption is made about the samples between
the long certified intervals.

## Sensitivity

[Ready.removed](../../../Rule30/HiddenTileIvySite.lean) proves suppression at
the same report date after a positive writer or child edit.
[Ready.changed](../../../Rule30/HiddenTileIvySite.lean) describes every match
in the entire edited history. Under the constant XOR rule the
reports on the two histories at k+1+m agree exactly when m mod 3
equals 1. The map acts after the marker has already passed the
station, so a later map cannot change the current report.

The returned mutable state has two bits. The raw moves are
renewed singleton tasks. This establishes unbounded feedback and
a fixed all-time reporter for these tasks. Feeding back a growing
queue and detecting its unscheduled halt remain open.
