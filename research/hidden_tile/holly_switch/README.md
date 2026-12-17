# A one-cell change switches a live three-bit queue to halt

[See the missing high](https://rule30.computer/#circuits?demo=growth&mode=holly&t=210058) ·
[Check the same tick on the live input](https://rule30.computer/#circuits?demo=growth&mode=holly&word=111&t=210058)

Load the [same six-rule program](../holly_six/README.md) twice.
Set site 73 high in one initial row and low in the other. Every
other cell is identical, including both periodic exteriors. No cell
is edited after initialization.

| Site 73 | Tape through four turns | What site −850 does |
| --- | --- | --- |
| 1 | 111 → 11 → 101 → 01 → 1 | Repeats every 417222 ticks from tick zero |
| 0 | 101 → 01 → 1 → ε → ε | First misses a high on tick 210058 |

[Direct.switch](../../../Rule30/HiddenTileHollySwitch.lean) proves the two
sensor traces agree **at every tick** except 210058 + 69537j for
j ≥ 0. The empty run also displays the fixed
[spatial alarm](../../../Rule30/HiddenTileHollyDetector.lean) from the
previous construction on ticks 209732 + 69537j and nowhere else.
The live run never displays that word. Both runs use the same
detector, with no instruction counter supplied at readout.

## The three switches

At initialization, sites **72, 73, 78** hold the first, second,
third tape digits. Pad to the right with zeros. For each of the
eight tapes ε, 1, 01, 11, 001, 011, 101, 111 this gives a distinct
setting. [Pins](../../../Rule30/HiddenTileHollyPlate.lean) proves only the
changed digits vary across initial rows.

Pack sites 72 through 83 with the lowest site first. The initial
word is 2876 + first + 2 × second + 64 × third. The first
[12 spin commands](../../../Rule30/HiddenTileHollyPins.lean) take 156 ticks.
Each accepts an arbitrary continuation east of the twelve-cell input.

At tick 156 and every 69537 ticks thereafter read sites 4, 6 and 7
as follows. This version permutes four of the internal codes.

| Tape | ε | 1 | 01 | 11 | 001 | 011 | 101 | 111 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Initial switches | 000 | 100 | 010 | 110 | 001 | 011 | 101 | 111 |
| Recurring register | 100 | 000 | 101 | 010 | 111 | 011 | 001 | 110 |

The input pins are read once. The register is where rewritten
data return. The [command table](../../../Rule30/HiddenTileHollyDirect.lean)
accounts for the permutation. The logical queue and rule sequence
are unchanged. [Direct.fixedProgram](../../../Rule30/HiddenTileHollyDirect.lean)
handles any cyclic tag program whose run stays in the eight-tape
alphabet. A reported empty turn k has the following events.

| Tick | Event |
| --- | --- |
| 156 + 69537k | The register contains 100. |
| 1121 + 69537k | The horizontal and vertical alarm words start. |
| 1447 + 69537k | Site −850 misses its high. |

The first 156 ticks cannot create an earlier alarm. To see why
the clock can already repeat from tick zero, look at the final
instruction of the six-rule program. Its last twelve commands are
the same spins used to load the switch settings. The
[return proof](../../../Rule30/HiddenTileHollySeam.lean) shows that every
cell west of site 72 has its initial value when that suffix begins.
This includes the whole initial light cone of the sensor during
loading.

~~~sh
make preload_fast orbit_fast
python3 -m research hidden_tile_holly_switch
python3 -m unittest discover -s tests -p test_hidden_tile_holly_switch.py -v
lake build Rule30.HiddenTileHollySwitch
~~~

The [replay](hidden_tile_holly_switch.py) scans all complete
one-column windows and checks the spatial word at each launch.
The [tests](../../../tests/python/hidden_tile/test_hidden_tile_holly_switch.py) check the
physical input differences and compare the two sensor columns.
The replay uses a finite prefix of the required commands. Lean
covers the infinite run with periodic exteriors. Queue capacity
remains bounded.
