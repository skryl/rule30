# Every update of a three-bit register

[Holly.complete](../../../Rule30/HiddenTileHolly.lean) realizes each of
the 8^8 functions from three bits to three bits in exactly **10296
ticks**. Read offsets 4, 6, 7 from the register origin as the
ordinary binary digits with weights 4, 2, 1. The output register
has moved 4752 sites west. Its three digits are therefore at sites
−4748, −4746, −4745 for an initial origin at zero.

[Packet.run](../../../Rule30/HiddenTileHolly.lean) accepts an arbitrary
eastern continuation. Every input shares the same western
control tape. The command returns the entire desired western
continuation together with the new register. [execute](../../../Rule30/HiddenTileHolly.lean)
composes any finite list of updates without intervention.

## Physical representation

Bit zero of each packed word is at its western end. The readable
digits are accompanied by other data-dependent cells. The input
selects a packet as a whole.

| Digits | Phase | Packet | Width |
| --- | --- | --- | --- |
| 000 | 3 | 515 | 10 |
| 001 | 6 | 1443 | 11 |
| 010 | 4 | 352 | 9 |
| 011 | 7 | 704 | 10 |
| 100 | 2 | 536 | 10 |
| 101 | 8 | 1176 | 11 |
| 110 | 1 | 112 | 10 |
| 111 | 5 | 472 | 10 |

The extra phase 0 has packet 131 of width 8. A single elementary
command advances by 13 ticks and 6 sites west. A control word 327684
occupying the 19 sites immediately to the west advances the phase by
one modulo nine. Two more operations make the full register possible.

| Command sequence | New phases from 0 through 8 |
| --- | --- |
| 327684 | 123456780 |
| 371829 then four copies of 327684 | 805167427 |
| 389105 then two copies of 327684 | 165405738 |

[Phase](../../../Rule30/HiddenTileHollyPhase.lean) proves all 27 transitions,
including protection of the western tape via a cut after 12 ticks.
[Key](../../../Rule30/HiddenTileHollyKey.lean) checks sequences of the three
operations for every transposition and every ordered merge on eight
values. Each sequence uses exactly 99 elementary commands.

[Plan](../../../Rule30/HiddenTileHollyPlan.lean) fixes one input value at a
time. Start with the identity. To set the next input's image, merge
it into the requested output if that output was used earlier. For
an unused output exchange it with the present image. The invariant
keeps every unassigned input separate from every other input.
Eight such steps suffice, giving 792 elementary commands.

The register stores three evolving bits. The code for a sequence
of maps is supplied initially. Its head moves west, and this result
alone gives no return to the original register site.

## Replay

~~~sh
make preload_fast orbit_fast
python3 -m research hidden_tile_holly 7 00001112 01234567 70401562
python3 -m unittest discover -s tests -p test_hidden_tile_holly.py
lake build Rule30.HiddenTileHolly
~~~

Each digit of a table is the image of the corresponding input
from 0 through 7. The example produces 111 → 010 → 010 → 100.
The [replay](hidden_tile_holly.py) reads the compact command
witnesses from the Lean table and reconstructs the installation.
It follows one ordinary Rule 30 cone, checking every packet cell
after each of the eight steps per function. The [tests](../../../tests/python/hidden_tile/test_hidden_tile_holly.py)
also check every command witness on all eight starting packets.
