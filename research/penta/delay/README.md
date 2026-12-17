# An autonomous wire between two Drum positions

Fix source block a ≥ 5 and destination block n ≥ a+6. Only site 7
of the initial row varies with the bit b. A finite control field depends
on the two block numbers. The row then evolves by ordinary Rule 30,
with **no assignments**. The reported values are literal cells.

| Tick | Site | Value |
|---:|---:|---|
| 0 | 7 | b |
| 39a+7 | −18a | !b |
| 39a+8 | −18a−1 | b |
| 39n | −18n−1 | b |
| 39n | −18n through −18n+7 | 01011000 |

The last eight cells are [phase 2](../../../Rule30/TwoFeedbackFive.lean) in
increasing spatial order. In a separate experiment assign only the
generated cell at tick 39a+8 to c. At the receiver the delivered bit
is now c, with **the same phase packet**. Both assertions hold for
every initial continuation east of site 7.

## The 1,417-block example

The [Drum](../drum/README.md) diagnostic uses a=418 and n=1835.
The complement is at (16309,−7524) and the bit at (16310,−7525).
At tick 71565, site −33031 receives the bit. The nine cells beginning
there are `001011000` or `101011000` according to the generated
cell, including after flipping it at tick 16310.

This realizes one selected connection **on a separate delay circuit**.
The source has the same two output coordinates as Drum. Its register
holds the transferred bit instead of executing the full interpreter.
The final western cells have no guarantee of installing the receiver's
next operation. Concurrent transfer of unboundedly many independent
bits and continued computation on the same row remain open.

## Construction

[Gate](../../../Rule30/PentaDelayGate.lean) uses packets 3 and 4, which differ
only at site 7. Under a low command the comparison at site −1 copies
that bit eight ticks later. Either setting c of this comparison
puts the next packet in phase 1+c. This includes the ordinary case.

[Word](../../../Rule30/PentaDelayWord.lean) gives a common control word for
every length L ≥ 5. Begin with `00000` for odd L or `000010` for even
L and append pairs of high commands to the required length. Both
words restore the original phase or its edited replacement. Five
blocks is minimal for this exact reset with the first low command.
Use lengths a and n−a−1.

[Exit](../../../Rule30/PentaDelayExit.lean) replaces the final block with the
58-bit field `0x2d9aa99dd077abc` beginning at relative site −58,
low bit first. Two short checked paths of one- and three-tick steps
carry both packets through the 39 ticks with an unrestricted eastern
suffix. The ordinary shield would prevent the desired early delivery.

[Board](../../../Rule30/PentaDelayBoard.lean) proves initialization and a finite
patch. With n−1 ordinary commands the western tail agrees with Dwell
below −939−633(n−1). Use zeros from site 8 for a finite installation.
[Link](../../../Rule30/PentaDelayLink.lean) gives the physical coordinates and
the single-cell diagnostic. Its `affine` theorem plugs in the visit
index S+(3+m)j+i and the 254+41m block width directly from Drum.

## Replay

```sh
make preload_fast orbit_fast
python -m research penta_delay 418 1835
python -m unittest tests.python.penta.test_penta_delay -v
```

The [replay](penta_delay.py) builds just the required backward cone.
[Tests](../../../tests/python/penta/test_penta_delay.py) include all four cases of the
long example when the native executables are available.
