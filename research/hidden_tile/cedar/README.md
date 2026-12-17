# A generated head renews its own Queue input

Cedar recovers **the same 232-cell raw input window** after every
generated mark or miss. It uses one fixed Queue reader, one program
and a single autonomous Rule 30 orbit. Flip the writer or generated
child of any occupied round on the positive loop. Every subsequent
input becomes zero and every subsequent mark disappears.

Import Rule30.HiddenTileCedarReplay. The namespace is
Rule30.HiddenTile.Cedar.

## The loop

[Cedar.cycle](../../../Rule30/HiddenTileCedarReplay.lean) gives a finite patch
between two fixed periodic exteriors. The zero and one rows differ
only at site 0. Read a singleton with appendants (1, ε) and mark
phase 1. A zero empties the tape. A one writes a new one, which
appears at the marked launch. Each round returns the result to a
fresh singleton on the same [Spruce reader](../spruce/README.md).

For round k starting at zero, take T = 12958k and J = −8688k.
Ticks and physical sites are given below.

| Tick | Site | Role |
| ---: | ---: | --- |
| T | J | Incoming bit |
| T + 8635 | J − 7980 through J − 7749 | Entire 232-cell raw input window |
| T + 8635 | J − 7951 | Writer |
| T + 8641 | | Empty launch on zero |
| T + 8733 | J − 7868 through J − 7850 | Generated comparison on one |
| T + 8733 | J − 7858 | Child bit on one, zero on a miss |
| T + 12958 | J − 8688 | Returned bit |

[Aligned.copy](../../../Rule30/HiddenTileCedarCycle.lean) proves equality of
successive windows, equality of the child sample and next writer,
and equivalence of the raw mark to the next positive tape parse.
The raw wait comes from the current program bit and singleton.
The positive launch follows 98 ticks later and the empty launch
follows six ticks later. All rounds use the same period-two clock,
header 0x3dac4126f, cut 32 and age calibration 5.

The procedure renews the singleton representation after the mark
or stop. A zero repeats a fresh miss. The phase and address restart
on every renewal. This result concerns one bit of recurrent memory.
The observation window moves west and no stationary alarm is used.

## Causal tests and a rearming variant

[consumed and changes](../../../Rule30/HiddenTileCedarReset.lean) identify
the occupied contacts and cover arbitrarily late interventions.
Flip just one of the two contacts of round k on the all-one loop.
Every later round has the full 232-cell zero window. All these
statements refer to separate runs with just one edit each.

A second installation inverts the returned bit before each writer.
[alternatingCycle](../../../Rule30/HiddenTileCedarReplay.lean) gives infinitely
many misses and successes on the same run. Either occupied veto
changes the phase of all subsequent launches. The interrupted
theorem proves the new alternating windows. More generally a
prescribed bit c before a writer selects whether to invert. The
only supplied data are the initial selector and those controls.

## Physical construction

The incoming selector meets a common low pair for one tick,
then a 6800-tick warm-up and the 1834-tick Spruce sequence.
[Entry.lift](../../../Rule30/HiddenTileCedarPulse.lean) grows a known
4286-cell field from that single bit, regardless of the old
eastern continuation. A 54-cell receiver word 0x35a135c72029c7
precedes the field, low bit first. The raw Queue window begins
709 cells east of the receiver origin.

The physical receiver stores zero by relative tick 266 on a
miss and one by tick 3374 after a positive launch. On a writer
or child veto it stores zero by tick 3164 or 3598 respectively.
[Ready.output, Ready.writer and Ready.child](../../../Rule30/HiddenTileCedarGate.lean)
return the bit at tick 4323 and preserve the entire prescribed
row below it. No computed bit is installed between rounds.

Each inverse stage uses the following row only at relative sites
at least 21646 farther east. This gives the [coordinatewise
construction](../../../Rule30/HiddenTileCedarStream.lean). For controls
with prefix n and period p, writing K = n+p, [recurring](../../../Rule30/HiddenTileCedarPeriod.lean)
gives an ultimately periodic western exterior. Its preperiod
plus period is at most 21646K + 2^(25916K). The eastern exterior
is blank. The western period bound is large even for constant
controls. The replay below uses exact finite causal cones.

## Independent replay

With hidden_tile_pin and orbit_fast built, try

~~~sh
python3 -m research hidden_tile_cedar 20
python3 -m research hidden_tile_cedar 20 --veto 12 child
python3 -m research hidden_tile_cedar 20 --control 1 --selector 0
python3 -m unittest discover -s tests -p test_hidden_tile_cedar.py
~~~

For 20 rounds the cone uses 432921 cells. Each round checks a
4340-cell field, both raw comparison bands, table bits and the
returned selector. A veto at round 12 changes the subsequent
seven tapes from ones to zeros. In the alternating installation,
the same intervention gives tapes 10101010101011010101.
