# Oak runs a finite menu between two fixed exterior words

Observe site **−8720** on every tick, starting at zero. Look for
the [same 31,291-bit word](../oak_detector/README.md) throughout
the trace. Every occurrence starts exactly 13,012 ticks into
a turn with an occupied generated launch. Any finite number
of preceding misses is possible.

The complete installations use a common western period of 101
cells and a blank eastern period. The two exterior words are
indexed outwards from the finite patch, as in `Encoding.row`.
The start of the patch depends on its number of turns.

Import `Rule30.HiddenTileOakTriple`. All theorem names here
are in `Rule30.HiddenTile.Oak`.

## A delayed response

[clock](../../../Rule30/HiddenTileOakTime.lean) uses the input length n.
The first n jobs all miss. One final job writes a one, reads
its generated child at the marked phase, and starts an
eastbound marker. The one occurrence of the detector word
starts at **153004 n + 13012** and ends 31,290 ticks later.
Either occupied contact can be vetoed in a diagnostic replay.
A single edit at the writer or at the child then removes all
matches forever. See `release`, `timed` and `silence`.

Every turn starts with a seven-tick card. The selector on site 0
chooses the value at site −4 or the complement of the value
at site −7. A miss selects the first entry of the next card.
The final card reverses that input. The delay is preset.
No modification of the orbit is required to wake the gate.

| Tick within a turn | Physical activity |
| ---: | --- |
| 0 | Selector on site 0 and both card entries |
| 7 | Next writer selected on site −7 |
| 8642 | Raw writer on site −7958 |
| 8648 | Empty launch on a miss |
| 8740 | Generated launch on site −7865 when occupied |
| 12965 | Result on site −8695 |
| 12967 | Complement and guard on sites −8697 and −8696 |
| 13011, 13013, 13015 | Three missing highs if occupied |
| 153004 | Same result restored to site 0 for the next card, if present |

The complete 232-cell Queue aperture begins at site −7987.
Each job starts the two-phase program (1, ε) at phase zero
with a fresh singleton. Phase 1 is marked. The last turn
has no further Queue job. Its marker continues over a permanent
period-101 field.

## A later decision controlled by the earlier contacts

[parityCode](../../../Rule30/HiddenTileOakTriple.lean) accepts any finite
binary word. For selector one, **three consecutive occupied
jobs occur exactly when the number of ones is odd**. The
detector checks the one word at three fixed offsets 0, 153004
and 306008. The first match in such a triple starts at
306008 times the input length plus 13012. Individual matches
can also occur during accumulation.

Each symbol gives two cards. The first reverses the previous
result. On a zero the second reverses again. On a one it keeps
the new result. The closing test reverses once and holds
twice. An intervening reversal prevents any earlier triple.
See [paired, computed and test](../../../Rule30/HiddenTileOakParity.lean).
The installer uses each symbol independently to choose its two
cards. Compiling their western predecessors can change many
physical cells. Changing only the initial selector changes
exactly one cell of the complete installation.

The theorem `sensitive` allows either occupied contact of
any earlier job, including the first job of the closing test,
to be flipped once. This reverses the decision in **both**
directions. The same cards continue to drive real raw writers
with the changed selector.

## Why the patch is finite

Each ordinary turn uses the [Ash](../ash/README.md) eastbound
return and pays for the seven-tick card with the final delay
of the old loop. In the final job the field continues all the
way west. At any finite observation time a sufficiently long
finite lane gives the very same sample. This proves the
[terminal waveform](../../../Rule30/HiddenTileOakField.lean) for all time.

At tick T = 153004 n + 12967, where n is the last job index,
the field is known on every site below −8799. A
[six-phase inverse calculation](../../../Rule30/HiddenTileOakPast.lean)
tracks the known part of the field backwards through any
predecessor. Six ticks cost 41 cells at its edge. At tick zero
the entire region below −8800 − 7T is fixed. At most 100
more cells align the exterior period. The
[encoder](../../../Rule30/HiddenTileOakInstall.lean) thus uses at most
**99671 + 1071028 n** cells. In the parity experiment n equals
twice the input length plus two.

The infinite-menu result in `Ready.decode` also permits
indefinitely many physical Queue renewals. Its western exterior
for ultimately periodic cards can depend on the menu. The
common-background construction above ends with a permanent
oscillator after a finite array. A growing mutable queue and
an autonomous stop test at an unbounded computation time
remain open.

## Exact replays

~~~sh
make hidden_tile_pin preload_fast orbit_fast
python3 -m research hidden_tile_oak --delay 1 --full
python3 -m research hidden_tile_oak --delay 1 --veto 1 writer
python3 -m research hidden_tile_oak --delay 2 --recurrent
python3 -m research hidden_tile_oak --word 1 --selector 1
python3 -m research hidden_tile_oak --word 1 --selector 0 --veto 0 child
python3 -m unittest discover -s tests -p test_hidden_tile_oak.py
~~~

The full one-miss installation has 1,170,614 patch cells.
Its match starts at tick 166016. With the word 1 and selector
zero the writers are 11000. Vetoing the first generated child
changes the writers to 10111 and creates a triple beginning at
tick 319020.

By default the replay constructs just the portion of the row in
the past of all requested observations. The full option checks
the complete installation against that prefix. The recurrent
option continues the indicated sequence with identity cards.
Each replay checks the two entries, writer and child, launch
of the returning marker and every sample of the stationary
column through one full period per requested card.
