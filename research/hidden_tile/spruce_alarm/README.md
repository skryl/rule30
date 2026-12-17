# A stationary detector reads the second generated head

Watch **sites −1066 through −1048 at every tick**. The pattern
in increasing site order is

~~~text
0111110101110100011
~~~

On the [Spruce](../spruce/README.md) installation this detector
has exactly one hit, at tick 6255 on input 1. Input 0 stays silent
forever. The two rows differ only at site 66. The observer has no
clock, enable input or launch schedule.

[One column or 13 adjacent cells](../spruce_scope/README.md) gives
the same answer on both inputs and all four edits. The one-column
test needs 16 ticks to distinguish a delayed false hit after a veto.

Import Rule30.HiddenTileSpruceAlarm. The namespace is
Rule30.HiddenTile.Spruce. [alarm, detects and detectsSecond](../../../Rule30/HiddenTileSpruceAlarm.lean)
prove the entire hit schedule and agreement with both source
predicates. The two programs are distinct. The first job generates
the input of the second job.

## Why this word

At the second generated launch this word is the **complete raw
Queue comparison band**, including the empty record following
the child. The theorem band equates the stationary test at tick
6255 with the complete parse of [1] at address 3 for any starting
row. The address of the generated bit is −1056. The word is
0x62ebe in low-bit-first integer notation.

## Four single-cell tests

Start each test anew from the positive input. Flip one bit on
the indicated tick, then continue with Rule 30. The detector
sees the edited row on the intervention tick. [veto](../../../Rule30/HiddenTileSpruceAlarm.lean)
proves that all ticks remain silent in each of the four tests.

| Edit | Tick | Site |
| --- | ---: | ---: |
| First writer | 6 | 72 |
| First generated child | 790 | 849 |
| Second writer | 6157 | −1149 |
| Second generated child | 6255 | −1056 |

## All-time proof

[Plate.complete](../../../Rule30/HiddenTileSpruceCone.lean) identifies 21020
initial cells of the existing encoding with a packed witness. The
western part is checked by forward evolution and backward uniqueness.
[SpruceScan](../../../Rule30/HiddenTileSpruceScan.lean) and
[SpruceFire](../../../Rule30/HiddenTileSpruceFire.lean) verify all 9800
initial ticks for both unedited inputs and all four edits.

[SpruceTail](../../../Rule30/HiddenTileSpruceTail.lean) proves that a
left-infinite alternating stripe extends through site −1834
by tick 6255 in every case. It advances at least two sites per
nine ticks. By tick 9711 it fixes site −1066 to one forever, so
the first detector bit already excludes any further hit.

For independent finite replay with hidden_tile_pin and orbit_fast,
run

~~~sh
python3 -m research hidden_tile_spruce_alarm 1
python3 -m research hidden_tile_spruce_alarm 0
python3 -m research hidden_tile_spruce_alarm 1 --veto 3
python3 -m unittest discover -s tests -p test_hidden_tile_spruce_alarm.py
~~~

The replay checks every tick through 9799 and the recovered
769-cell stripe at tick 9800. The Lean proof supplies the
infinite continuation.
