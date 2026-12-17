# Nine distinguishable eastbound arrivals

A single launcher now sends **all nine phases** of the Holly moving
register through the period-101 Compass medium. The earlier
[eight-label route](../holly_pass/README.md) used eight of those
phases. The ninth label could reserve a separate empty marker while
keeping eight data values distinct.

The [stationary return](../holly_nine_return/README.md) now
recovers all nine reusable packets. The outward trip below also works
for arbitrarily long distances.

## What travels

Choose a distance parameter n ≥ 64. The same western program works
for all nine inputs and every continuation east of the selected
packet. Eighteen spins and command 280019 take 247 ticks. The next
640 ticks cross a common blank spacer. A 24-site patch then launches
the eastbound defect. The front advances one site east every ten
ticks. No later choices or writes are needed.

For a replay, inspect eleven possible points in order of k from 0
through 10. Each is an ordinary Rule 30 bit.

```text
tick = 1398 + 10n + 9k
site = n − 835 + 11k
```

The first low is exactly at the index given below. All earlier
readings are high. Nothing is assumed about readings after the first
low. At n = 5,752 these are the measured contacts.

| Phase | First low k | Tick | Site |
| --- | --- | --- | --- |
| 0 | 0 | 58,918 | 4,917 |
| 1 | 4 | 58,954 | 4,961 |
| 2 | 9 | 58,999 | 5,016 |
| 3 | 1 | 58,927 | 4,928 |
| 4 | 7 | 58,981 | 4,994 |
| 5 | 10 | 59,008 | 5,027 |
| 6 | 8 | 58,990 | 5,005 |
| 7 | 3 | 58,945 | 4,950 |
| 8 | 6 | 58,972 | 4,983 |

The sample sites move across a small spacetime window. This readout
illustrates the physical separation. It does not constitute a
stationary halt detector. The delivery theorem additionally gives
the common incoming boundary history and each known packet prefix
needed by a physical receiver.

## Verify

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_nine --distance 5752
python -m unittest discover -s tests -p test_hidden_tile_holly_nine.py
```

The [replay](hidden_tile_holly_nine.py) loads a common western
program and checks all nine inputs. The tests include a scalar
check at the minimum distance and an accelerated long-distance run.

* [Tack](../../../Rule30/HiddenTileHollyNineTack.lean) verifies the common
  commands, the resulting packets and the distinct delay labels.
* [Climb](../../../Rule30/HiddenTileHollyNineClimb.lean) certifies 400 known
  cells for each phase after the blank spacer.
* [Prime](../../../Rule30/HiddenTileHollyNinePrime.lean) checks the nine
  launches with finite one- and three-tick prefix bounds.
* [Pass](../../../Rule30/HiddenTileHollyNinePass.lean) proves the contact
  conditions and first-low timing at every distance n ≥ 64.
