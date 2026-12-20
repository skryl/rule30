# Two computed bits on one orbit

[CrossInput](../../../Rule30/HiddenFollowCrossInput.lean) supplies both
coordinates of the [four-state wheel](../../../Rule30/GridRevisitPhaseWheel.lean).
The state is never evaluated by the installer. The fields on the two
sides of the input program are loaded independently.

At one translated origin the machine computes `A OR B` at tick 155 and
`E = (A OR B) AND C` at tick 375. The first sample reads `!E` at tick
1909. The next sample reads E at tick `2780 + 34 E`. Each subsequent
unary instruction takes 3742 ticks and preserves this displacement. The
first unary instruction may overwrite the sample, e.g. reset and then
toggle once for each enabled operand. Call the last computed bit d.

Given n unary instructions, fix an output site j and let
`T = 3163 + 3742 n`. The source origin is `j + 962 + 1241 n`. At
`T - 383 + 34 E`, site `j + 136 + 34 E` holds d. The entire western
continuation at T is arbitrary and common to all operands and programs
of that length. Only the right-hand input edge depends on E and d.

| E | d | Wheel index | Pulse | Offset from T |
|---|---|---|---|---|
| 0 | 1 | 0 | high | 0 |
| 0 | 0 | 1 | base | 8 |
| 1 | 1 | 2 | high | 34 |
| 1 | 0 | 3 | base | 42 |

[CrossProgram.ready](../../../Rule30/HiddenFollowCrossProgram.lean)
applies any map on these four states, returning to the same input format
21176 ticks later and 7480 sites west. A swap can make the timing bit
control the next payload. Arbitrary finite programs can feed the same
stationary detector. With no wheel steps the probe is NOR of E and d.
With m increments it selects `(2 E + !d + m) mod 4 = 1`.
[CrossAlarm](../../../Rule30/HiddenFollowCrossAlarm.lean) proves the alarm
condition for **all** ticks. Both exteriors are fixed periodic rows.

These are two live Boolean coordinates. Their four-state transition
table is complete, but the program still uses a preloaded sequence of
plates. The construction supplies neither unbounded rewritable storage
nor a universal computer.

## Replay

From the repository root after building `orbit_fast` and `hidden_tile_pin`,

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_cross 1 0 1 0NHN
python -m research.hidden_tile.follow.hidden_tile_follow_cross 1 0 1 0NHN --flip
python -m research.hidden_tile.follow.hidden_tile_follow_cross 1 0 0 1 --table 2031
python -m research.hidden_tile.follow.hidden_tile_follow_cross 1 0 0 0 --alarm
```

The first two use the same initial row. Flipping only the sample at
tick 1909 leaves the later payload zero while advancing it 34 ticks.
The wheel index changes from 3 to 1, reversing the raw decision. This
flip is a diagnostic intervention. The ordinary machine has no edits.

The default replay omits the large fixed detector and checks the raw
decision. The last invocation includes that detector and samples the
three ticks around the predicted report. On AVX-512 it sees the 193-cell
marker at tick 997673. The finite check supplements the Lean proof.
