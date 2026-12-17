# Why the relay cannot simply reload

The [two-control relay](../link_relay/README.md) can repair a link,
move a marker and send a packet back over that link. Recreating
its literal starting pattern at the new station would already
betray the previous station to the detector.

Suppose at time `T` the whole medium through station `e` has
phase 3 and the first 53 eastern cells agree with the relay.
The late input, at `e+93`, is unrestricted. Then two readings
13 ticks apart necessarily differ.

| Early bit | Site | Earlier reading | Later reading |
|---|---|---|---|
| 0 | e−41 | 1 at T−12 | 0 at T+1 |
| 1 | e−41 | 0 at T−10 | 1 at T+3 |
| 0 | e | 0 at T−7 | 1 at T+6 |
| 1 | e | 0 at T−4 | 1 at T+9 |

Each row applies when its earlier time is nonnegative. There is
no assumption about the clock history before `T`. A selector
installed at time zero therefore remains valid.

## Consequences for growth

An exact repair over 53 ticks while the old station stays on its
phase-3 schedule cannot restore even this 53-cell prefix. The
[31-cell marker](../link_handoff/README.md) can reappear. A longer
supply of the same preparation would run into the obstruction
above. A continuing handoff needs a different physical condition.

## Verification

[Rewind](../../../Rule30/MovingLinkRewind.lean) reconstructs a necessary
earlier bit from a later window. At every tick it tests the four
possible eastern boundary pairs and solves for every cell to their
west using Rule 30. Only the common low prefix is used in the next
backward step. For example, the 94 cells comprising the new link
and 53 relay cells give successive prefix lengths
`91, 84, 78, 74, 69, 59, 55, 43, 38, 33, 29` on the low
branch. The twelfth step forces the old site high.

[Reload](../../../Rule30/MovingLinkReload.lean) and
[ReloadHere](../../../Rule30/MovingLinkReloadHere.lean) prove the table.
[ReloadClock](../../../Rule30/MovingLinkReloadClock.lean) proves the
incompatibility with the original 53-tick handoff.

```sh
lake build Rule30.MovingLinkReloadHere
make orbit_fast
python3 -m research moving_link_reload
python3 -m unittest discover -s tests -p test_moving_link_reload.py
```

The independent replay builds sample finite preimages and checks
the two readings using the forward native runner. The universal
claim about all possible preimages comes from the Lean proof.
