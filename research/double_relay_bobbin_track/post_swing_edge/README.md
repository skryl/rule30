# Late listening at both Solo Edge gates

The [four-read station](../post_swing/README.md)
works on both polarities of the [Solo Edge receiver](../../watch_head_canal/solo_edge/README.md)
without changing its preparation. It compares the cells at −2 and −1
to the cells at −1 and 0 eleven ticks later. Start this test on
every tick, even after an arbitrarily late cold restart.

[Contact](../../../Rule30/DoubleRelayBobbinTrackPostSwingContact.lean)
proves the following from time zero on the complete Track rows.

* The long receiver reports after every cutoff if the selected
  moving command is low. Its high branch stays silent.
* The short receiver reports after every cutoff if that same
  command is high. Its low branch stays silent.
* The long receiver generates a complement at offset 396 and a copy
  at offset 440. Setting just the first pin high, or just the second
  low, forces repeated reports from then on. The opposite settings
  silence the corresponding receiver.

A two-counter program halts exactly when **some** command choice for
the long receiver gives reports after every cutoff. This quantifier
matters. Choosing a different command can change the installed row.
One installation does not scan all possible halting times.

## One contact replay

Run `python3 -m research double_relay_bobbin_track_post_swing_edge` with and without
`--start 4096`. The executable example starts at the selected contact
with marker 137. Its two editable sites are 325 and 301.
Each column gives the first completion after arming.

| Contact bit | Single flip | Start 0 | Start 4096 |
| --- | --- | ---: | ---: |
| 0 | None | 1376 | 4107 |
| 0 | 396 or 440 | Silent | Silent |
| 1 | None | Silent | Silent |
| 1 | 396 or 440 | 1376 | 4107 |

Both runs use ordinary Rule 30 between edits. The local replay omits
the earlier Track construction. [The proof](../../../Rule30/DoubleRelayBobbinTrackPostSwingEdge.lean)
covers arbitrary data to the east of the receiver. At tick 638 a
positive branch has launched a marker at J + 58. It reaches a
westbound state at J + 45 by tick 769 or J + 46 by tick 780.
The replay takes the larger of the two bounds needed for a fresh
comparison after restart.
