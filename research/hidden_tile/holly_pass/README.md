# Eight labels on the same eastbound signal

[Holly](../holly/README.md) can apply any function of three bits.
A single update moves its register 4,752 sites west. Returning all
eight values to the starting point requires preserving three bits
on the eastward journey as well.

## Verified in Lean

[Home.delivered](../../../Rule30/HiddenTileHollyPass.lean) converts all eight
inputs into eight distinct arrivals. Pick any n ≥ 40. Use the same
western program for all eight inputs. The starting register is read
at sites 4, 6 and 7, and all cells beyond the packet are unrestricted.

| Input | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Label m | 3 | 4 | 7 | 5 | 0 | 2 | 6 | 1 |

[Twenty-five commands](../../../Rule30/HiddenTileHollyTack.lean) take 325
ticks. A [blank spacer](../../../Rule30/HiddenTileHollyClimb.lean) takes 640
more. Then a [29-site patch](../../../Rule30/HiddenTileHollyPrime.lean)
sends each input into a distinct offset on the period-101
[Compass medium](../../../Rule30/CompassTravel.lean).

The leading signal moves east by one site every ten ticks. At
tick 1316 + 10n + 9m the received pattern starts at site
n − 846 + 9m. Its first defect is 2m cells farther east.
Before that contact the receiver's first two moving columns
remain in phase over the 9m-tick wait. The encoder does not
need to know the label to place this receiver.

## Full return to the three sites

The [replay](../holly_home/hidden_tile_holly_home.py) chooses n = 5752. A
426-site receiver compresses the eight delays into eight distinct
24-site packets on tick 59150. Seven commands convert them to
Holly registers at tick 59241. The last 10296 ticks take the
result back to sites **4, 6 and 7**, for **69537 ticks per turn**.
The [full return proof](../holly_home/README.md) covers compression
and repeated updates by any sequence of three-bit functions.
The arrival theorem above covers the incoming signal at every distance.

~~~sh
make preload_fast orbit_fast
python3 -m research hidden_tile_holly_home 7 23456701 76543210 00002237
python3 -m unittest discover -s tests -p test_hidden_tile_holly_home.py -v
lake build Rule30.HiddenTileHollyPass
~~~

This example reads 111, 001, 110, 011 on a single orbit, without
writing any cells after initialization. The [tests](../../../tests/python/hidden_tile/test_hidden_tile_holly_home.py)
check the return of all eight values under one common program.
The register has bounded capacity. A clocked read at the prescribed
period is an external reading, with no claim of a halt detector.
