# An eleven-tick empty-tape signal

Read **site −884** at every tick from time zero. On the
[stationary tag machine](../tag/README.md) with appendants
`ε, ε, 011`, the word **10011100101** starts exactly at

    17380 n + 2107

for every command n whose incoming tape is empty, and nowhere else.
The test needs no knowledge of n. Each start becomes visible ten
ticks later. The [15-site row detector](../tag_row/README.md)
recognizes the same starts immediately.

For the 16 admissible input tapes the same Rule 30 encoding and the
same periodic exteriors work at every step. For example, input `01`
first empties after two commands. Its first signal starts at tick
36,867. Input `011` repeatedly appends `011` and is silent forever.
This result concerns a finite dictionary with at most seven occupied
slots. It leaves arbitrary length and unbounded storage open.

## Every tick of the proof

The seven middle samples contain the [open-lane word](../beat/README.md).
They suffice while the sensor follows the common stock. The approach to
the receiver has other seven-tick matches. The extra four samples
exclude them on these two particular landing commands.

| Ticks within a turn | Certificate |
|---|---|
| 0–14,284 | The common [prefix](../../../Rule30/TagRelayApexBeaconPrefix.lean) plus the phase-five high |
| 14,285–15,631 | The known stock edge and the first receiver face |
| 15,632–15,943 | A light cone within the 1,661-site face |
| 15,944–16,991 | The receiver's common pair history and the western part of its output |
| 16,992–17,379 | The [1,437 known sites](../../../Rule30/TagRelayApexTagWest.lean) west of the received message |

The [flight proof](../../../Rule30/TagRelayApexTagShortFlight.lean) uses the
[Bell110 reverse strip lemma](../../../Rule30/ForwardLoomBraidBell110DockFence.lean).
The two edge values at each tick and the final strip determine the
earlier strip by left permutivity. The [gap check](../../../Rule30/TagRelayApexTagShortGap.lean)
covers the last 3,105 starts of each landing, including the ten
windows crossing into the next turn. [Short.alarm](../../../Rule30/TagRelayApexTagShort.lean)
then handles all time.

**Eleven is minimal** for a consecutive word at this site. Every
ten-tick block on every admitted orbit also occurs on the never-empty
`011` orbit. The [proof](../../../Rule30/TagRelayApexTagShortSize.lean) supplies
a specific copy in its first turn for each block spanning an extra high.
All other samples already coincide.

## Replay

```sh
make orbit_fast preload_fast
python -m research tag_relay_apex_tag_short 1 --visits 6
python -m research tag_relay_apex_tag_short --certificates
python -m unittest tests.python.tag_relay_apex.test_tag_relay_apex_tag_short
lake build Rule30.TagRelayApexTagShortSize
```

The tests compare every possible start over six visits on all sixteen
tapes, including the ten samples beyond the final boundary. The
certificate replay also checks the Lean constants against independent
Rule 30 evolution.
