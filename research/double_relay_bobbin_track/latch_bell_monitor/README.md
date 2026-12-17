# Listening at every aligned return

The [Bell](../latch_bell/README.md) seven-residue
meter has two refinements on the original unpadded eight-rule Latch.
Both assume the external Walker and the B75 delivery interface from
that note, including one external cell clear for each high.

## Four highs after calibration

Look for three consecutive elapsed residues **3, 3, 4**. On the
prepared clock this can start at any high. On the literal Script
clock, remember the first measured gap u modulo seven and multiply
all gap residues by u² modulo seven. The first two highs furnish that
calibration. After calibration the search can restart at any high.

[Bell.short_decode](../../../Rule30/DoubleRelayBobbinTrackLatchBellFour.lean)
forces the first two original command gaps to be 10 and 14, or the
last two to be 10 and 10. Two tens give the ordinary Latch test.
A fourteen can occur only from the last high of an X generation.
If that generation has another bit, the previous high is at most
nine commands earlier. Hence a ten followed by a fourteen forces a
singleton. [Bell.ten_fourteen](../../../Rule30/DoubleRelayBobbinTrackLatchBellTurn.lean)
proves this directly. The older 4, 3, 3, 4 pattern implies recurrence
of the shorter one. `Bell.four_late` and `Bell.literal_four` give the
arbitrarily late equivalences.

## A finite listener for the original five-high signature

[Reader](../../../Rule30/DoubleRelayBobbinTrackLatchBellReader.lean) has
fourteen states. Two states wait for synchronization and calibration.
The other twelve store one of three scale residues and a matched
prefix length in 0 through 3 for **4, 3, 3, 4**. The final four of a
match also starts a fresh prefix. A silent return leaves the state
unchanged and never rings.

Read sites −2, −1, 5 and 6 one tick after **every** aligned 524,288-tick
return. [Bell.monitor](../../../Rule30/DoubleRelayBobbinTrackLatchBellMonitor.lean)
identifies all firing returns, including the effect of every intervening
silent reading. `Bell.fixed` gives one stationary receiver for all
literal Script inputs with arbitrarily late alarms exactly on halting
inputs. The fourteen states describe the external finite listener on
those cells. The result assumes aligned observations and the two
initial calibration pulses.

```sh
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_bell.py'
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_span.py'
```

The first suite tests the five-high listener. The second checks both
local certificates for the four-high rule on source replays and tests
a [modified source with a three-high rule](../latch_span/README.md).
