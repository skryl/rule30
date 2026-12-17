# A generated branch drives a stationary oscillator

Read **site 2 on every tick**. The cell repeats a period of
eleven until a missing high, or keeps its period forever. Two
consecutive zeros identify that same break with just one saved
bit. There is no need to know how long the computation takes.

Import Rule30.HiddenTileMapleLiteral. The namespace is
Rule30.HiddenTile.Maple.

## An earlier mark can prevent the break

The input is a selector followed by literal pairs. A selector
of zero takes the first entry, and one takes the second. Each
selected bit becomes a complete 232-cell Queue input for the
[Spruce reader](../spruce/README.md). Its cyclic appendants
are (1, ε) and phase 1 is marked. A one generates the next
one. A zero gives an empty launch. The generated result selects
the entry on the next card. The terminal samples the last result,
or the initial selector when there are no cards.

Try input **10110**. The first card 01 selects one, producing a
generated mark. The second card 10 therefore selects zero and
the oscillator keeps running forever. Flip only the first
generated one at tick 8740, site 234649. The second card now
selects one, produces its own generated mark and breaks the
oscillator at tick **476174**. Flipping just the first writer
at tick 8642, site 234556 has the same effect.

[State.branch](../../../Rule30/HiddenTileMapleChain.lean) relates the
actual generated sample to the next physical writer and its
raw parse. [entries](../../../Rule30/HiddenTileMapleHigh.lean) proves
that changing one table entry changes just one cell of the
entire row at the moment of choice, after any earlier jobs.
The backward installation may change many initial cells.
It never supplies the sequence of selected outcomes.

A card with distinct entries propagates either choice. When
all later cards have this property,
[choice and decisive](../../../Rule30/HiddenTileMapleLiteral.lean)
prove two consequences.

* The preceding generated mark or miss determines which single
  entry can reverse eventual detection.
* Flipping an occupied writer or its generated child reverses
  eventual detection. These are separate single-edit runs.

For general pairs, [State.vetoWriter and State.vetoChild](../../../Rule30/HiddenTileMapleVeto.lean)
give the exact changed reading after running the entire remaining
suffix from zero.

## Monitoring every generated launch

Start with zero and take cards whose second entries are all one.
After a mark every later card again selects one. In this case
[marked](../../../Rule30/HiddenTileMapleLiteral.lean) equates two zeros
on site 2 to the existence of **any** generated mark on that
orbit. For input 001011101 the four raw singletons are 0011.
The first break occurs at tick 951748. A veto of the first
generated head suppresses that break and every later one.

For unrestricted pairs only the terminal result is monitored.
The construction supports any supplied finite number of jobs.
Each is a fresh singleton calculation. The physical control
state is one bit, and the terminal placement uses the card
count. Monitoring an indefinitely renewed stream with no
supplied terminal remains open.

## Layout

With k cards the [patch](../../../Rule30/HiddenTileMapleCode.lean) has
294 + 121106k cells beginning at site 9. Its left exterior is
the period-143 Flare field, and the right exterior is blank.
For card i counting from zero, put t = 12965i and
j = 302 + 121106k − 8695i.

| Tick | Site | Role |
| ---: | ---: | --- |
| t | j | Selector |
| t | j − 4 | First entry |
| t | j − 7 | Complement of second entry |
| t + 7 | j − 7 | Selected bit |
| t + 8642 | j − 7987 through j − 7756 | Raw singleton window |
| t + 8642 | j − 7958 | Writer |
| t + 8648 | | Empty launch on a miss |
| t + 8740 | j − 7865 | Child on a mark, zero on a miss |
| t + 12965 | j − 8695 | Next selector |

A [seven-tick card](../../../Rule30/CompassBellCrestPivotPortMux.lean)
feeds a [Cedar](../cedar/README.md) renewal. The last selector
reaches a Flare key at index 21 + 8647k.
[State.trace, State.pair and State.sent](../../../Rule30/HiddenTileMapleAlarm.lean)
give the exact period-eleven behavior. For a final one the
first missing high is at tick 600 + 237787k. The word 0011 at
sites −2 through 1 follows one tick later.

## Replays

~~~sh
make hidden_tile_pin orbit_fast
python3 -m research hidden_tile_maple 10110
python3 -m research hidden_tile_maple 10110 --veto 0 child
python3 -m research hidden_tile_maple 001011101
python3 -m research hidden_tile_maple 001011101 --veto 2 child
python3 -m unittest discover -s tests -p test_hidden_tile_maple.py
~~~

Full runs check the raw contacts, the 4340-cell receiver field
and the exact Flare key. They scan the oscillator and spatial
alarm through 22 ticks beyond the possible break. The short
option stops at the final key. Permanent silence is proved
in Lean.
