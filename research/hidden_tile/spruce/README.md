# A generated Queue bit supplies another raw Queue tape

A single input bit changes the commands of a later Queue job.
The later reader is fixed for both branches. Its complete tape,
raw appendant bit, wait and generated head are read from the
ordinary Rule 30 orbit. Nothing is inserted after tick zero.

The [stationary alarm](../spruce_alarm/README.md) is the full
generated comparison band of the second Queue. It occurs at the
same nineteen sites exactly once on input 1 and never on input 0.
The [Cedar loop](../cedar/README.md) reuses the second program
indefinitely in a moving window.

Import Rule30.HiddenTileSpruceCode. The namespace is
Rule30.HiddenTile.Spruce.

## Four physical contacts

[Spruce.single](../../../Rule30/HiddenTileSpruceCode.lean) proves that the
two inputs differ at exactly site 66 of the entire infinite row.
Each has 30802 cells in its patch from −26462 through 4339 and
the same two periodic tails.

| Tick | Site | Role | Value on the positive run |
| ---: | ---: | --- | ---: |
| 0 | 66 | Input b on the first tape 0b | 1 |
| 6 | 72 | First writer | 1 |
| 790 | 849 | First generated head | 0 |
| 4323 | 1 | Stored result released | 1 |
| 6157 | −1149 | Second writer, now reading singleton b | 1 |
| 6255 | −1056 | Second generated head | 1 |

The first program has appendants (ε, 1, ε) and marked phase 2.
Its first launch removes zero. The writer consumes b, leaving
one generated symbol on input 01 and an empty tape on 00.
The empty launch occurs at tick 54. The occupied launch occurs
at tick 790 and has physical polarity zero.

The second program has appendants (1, ε) and marked phase 1.
Its tape is the singleton result of the first job. On zero the
second writer consumes the whole tape and reaches an empty launch
at tick 6163. On one the writer appends one and reaches its marked
generated head at tick 6255.

[Start.same and Start.contacts](../../../Rule30/HiddenTileSprucePass.lean)
connect the two jobs and identify the four occupied contacts.
[Window.duration, Window.moves and Window.decides](../../../Rule30/HiddenTileSpruceQueue.lean)
give the second raw transition and agreement with its marked
source. The first job supplies a new input to a distinct program.
The result covers the two jobs through the second mark or stop.

## One common second reader

[Spruce.reader](../../../Rule30/HiddenTileSpruceClock.lean) uses period 2,
initial age 5, cut 32 and header 0x3dac4126f. Tap numbers 1, 4, 6
and 9 have positions 29, 24, 20 and 13. For a launch t ticks after
6157, position i is physical site −1178 + t + i. The actual
one-bit raw table is read one tick later on position 33.

| Launch | Age | Comparison positions | Bits in increasing site order |
| --- | ---: | --- | --- |
| Second input 0 | 5 | 21 through 32 | 011010110111 |
| Second input 1 | 7 | 21 through 32 | 011100011111 |
| Empty | 8 | 21 through 32 | 111010100011 |
| Generated 1 | 56 | 14 through 32 | 0111110101110100011 |

The first result at site 1 enters a common 1834-tick sequence
whose low controls are installed in the initial patch. From
this one bit [Input.arrival](../../../Rule30/HiddenTileSprucePulse.lean)
proves a 232-cell window at tick 6157, independent of the old
eastern continuation. All second-reader cones fit inside that
window. The same theorem also retains a separate copy of the bit
at site −1833 and leaves the lower continuation free.

## Single-cell interventions and replay

Change one occupied contact in a separate positive run. Either
first-job edit changes the complete second tape from 1 to 0.
Editing the second writer removes every marked parse at the
generated launch. All three choices change the physical bit at
tick 6255, site −1056 to zero. Editing the generated head itself
removes every positive-head parse there. See [Window.veto and
Window.childSite](../../../Rule30/HiddenTileSpruceContact.lean) and
[Start.edits and Start.vetoes](../../../Rule30/HiddenTileSprucePass.lean).

With hidden_tile_pin and orbit_fast built, run

~~~sh
python3 -m research hidden_tile_spruce 1
python3 -m research hidden_tile_spruce 0
python3 -m research hidden_tile_spruce 1 --veto 0
python3 -m research hidden_tile_spruce 1 --veto 1
python3 -m research hidden_tile_spruce 1 --veto 2
python3 -m unittest discover -s tests -p test_hidden_tile_spruce.py
~~~

The four output bits record the initial input, released result,
second writer and final head site in that order. They give 1111
and 0000 on ordinary inputs, then 1000, 1000 and 1110 under the
three diagnostic edits.
