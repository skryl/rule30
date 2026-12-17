# Returning over a newly repaired link

The [53-tick repair](../link_handoff/README.md) can carry a real message
back to the old receiver. Two initial bits choose a direct return, a
return from the next station, or permanent silence. One fixed site
detects either return by comparing its current bit with its value
13 ticks earlier.

## The three outcomes

Take any distance `n ≥ 0` and place the original sender at `d = 41n`.
Install the Canal medium through `d` at phase 3, then the following
integer low bit first in the next 239 cells, padding with zeros.
The remaining eastern row is arbitrary.

```text
0xbdeb5e8faf8a94b3e9b253d17ce74a
```

Both control bits start at zero. Set either or both to one before
running ordinary Rule 30. The detector observes site 0 at every tick.

| Early bit at d+28 | Late bit at d+93 | First packet at site 0 | First clock break at site 0 |
|---|---|---|---|
| 1 | either | 112 + 129n | 113 + 129n |
| 0 | 1 | 294 + 129n | 295 + 129n |
| 0 | 0 | never | never |

[MovingLinkChoice](../../../Rule30/MovingLinkChoice.lean) proves the
two literal bit positions, packet timings and permanent silence.
[MovingLinkClock](../../../Rule30/MovingLinkClock.lean) proves both directions
of the fixed-site test. The clock break is the first tick when the
bit differs from its value 13 ticks earlier.

## How the late bit acts

For either late input with the early bit low, the initial marker
`0x517ce74a` at `d+1…d+31` disrupts the next link. At tick 53
the entire lower half-line through `d+41` has the correct phase.
The first 30 cells of the new marker agree on the two branches.
The last cell, at `d+72`, reads the complement of the late bit.

* A one in this last cell restores the original marker. This branch
  enters a permanent lock at the new station on tick 187.
* A zero there accompanies a packet at the new station on tick 165.
  It travels west through the fresh link in 129 ticks, reaching
  the old station on tick 294.

A separate diagnostic copy of the firing orbit restores only the
last marker bit on tick 53. That copy stays silent and locks at
the new station on tick 161. This proves a causal veto on this
row. The two legal continuations also differ east of the marker.
The single marker bit alone gives no general launch guarantee.

## Scope

[The handoff](../../../Rule30/MovingLinkRelay.lean) supplies a full 145-cell
eastern condition for the terminal stage. [The composition
lemmas](../../../Rule30/MovingLinkStage.lean) transport a later packet or
an infinite quiet trace back across a fresh link. The initial
bits are supplied at installation. Generating them from queue
execution and sustaining an open-ended series of repairs remain open.

```sh
lake build Rule30.MovingLinkClock
make orbit_fast
python3 -m research moving_link_relay --distance 5
python3 -m unittest discover -s tests -p test_moving_link_relay.py
```

The replay prints all four ordinary input pairs first. Its final
line reports the diagnostic intervention separately.
