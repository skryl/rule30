# The Ivy alarm stops at site zero

Fix any stream of instructions for the [Ivy station](../ivy_alarm/README.md).
Vary its two input bits and every cell east of the eight-cell packet.
Allow either the original packet format or the
[literal format](../ivy_literal/README.md). **All sites strictly west
of zero agree on every tick.** This also holds for the separate runs
where one occupied writer or generated child is flipped once.

The boundary is sharp. A literal change at site 16856 can change
site zero at tick 24483. It never changes site −1.

## Why the signal cannot propagate farther west

Only three samples at site zero per turn can differ between these
runs. [Mask](../../../Rule30/HiddenTileIvyMask.lean) computes the adjacent
site directly on the return trajectory. Times are relative to
the start of any 194945-tick turn.

| Tick | Site zero can distinguish | Site −1 |
| ---: | --- | ---: |
| 24483 | Occupied or missed launch | 1 |
| 24517 | Occupied or missed launch | 1 |
| 24616 | Empty packet or another state | 1 |

The next value at −1 is its western neighbor XOR the OR of sites
−1 and zero. The high bit at −1 masks the data on all three
ticks. [Insulated.west](../../../Rule30/HiddenTileIvyInsulation.lean)
then follows by induction, with an arbitrary value permitted at
each of these three dates. The ordinary runs have no interventions.
[Cut](../../../Rule30/HiddenTileIvyCut.lean) connects both packet formats and
their individual diagnostic runs to this invariant.

## Consequences for a second clock

* [Insulated.periodic](../../../Rule30/HiddenTileIvyCurtain.lean) gives the
  whole western half-line a period of 194945p after n turns whenever
  the controls have period p from turn n onward. Packet activity,
  including exhaustion, can differ between successive periods.
  Two control histories with equal remaining instructions also
  have identical western futures from their respective turn starts.
* [Insulated.neighbor](../../../Rule30/HiddenTileIvyNeighbor.lean) allows
  another complete Ivy station with its sensor anywhere strictly
  west of zero. Start it after any common delay. Whenever both
  histories support that station, they yield the same occupancy,
  generated sample and **all 232 raw aperture bits** on each of
  its turns. Even its control streams may differ. The conclusion
  uses the physical relation between its sensor and its aperture.
  It does not assume that two such stations can actually coexist.

Import `Rule30.HiddenTileIvyCurtain` in the namespace
`Rule30.HiddenTile.Ivy`. The result concerns this interface and
common eastern instructions. It leaves open changes to the return
geometry or an additional channel east of zero.
