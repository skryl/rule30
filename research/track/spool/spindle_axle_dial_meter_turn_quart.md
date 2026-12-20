# Four cyclic instructions with a full physical return

The [reversing counter](spindle_axle_dial_meter_turn_tempo.md) now accepts
**any four instruction bits**, in any order, and repeats that script
forever. Its data are a two-bit unsigned value and a direction. All
16 scripts and all eight data states have the same western blank tail
and the same eastern 20-cell periodic tail. Only sites 6 through 200
vary at initialization. For each script, sites 6, 7 and 8 take all
eight possible values independently of the remaining sites.

| Instruction | Counter | Direction |
| --- | --- | --- |
| 0, hold | Retain both bits | Reverse exactly on an odd value |
| 1, update | Add one for + or subtract one for −, modulo four | Retain |

One instruction takes 12,288 ticks. If the initial row encodes state
`s`, the row at the end of the instruction, shifted back 12,288 sites,
agrees **at every site from 6 eastward** with the initial row for
`next(s)`. That state rotates the program, updates the two data bits
and carries the new direction. This is a return of the complete
195-cell code and its continuation. Western cells no longer needed
by the moving machine may differ.

## An example

Run the script `1101` on 1 with negative direction. A single ordinary
Rule 30 run gives the following readings.

| Tick | Instruction | Input | Sign | Written |
| --- | --- | --- | --- | --- |
| 0 | 1 | 1 | − | 0 |
| 12,288 | 1 | 0 | − | 3 |
| 24,576 | 0 | 3 | − | 3 |
| 36,864 | 1 | 3 | + | 0 |
| 49,152 | 1 | 0 | + | 1 |
| 61,440 | 1 | 1 | + | 2 |
| 73,728 | 0 | 2 | + | 2 |
| 86,016 | 1 | 2 | + | 3 |

The first hold sees a newly written 3 and reverses the direction.
The next hold sees 2 and keeps it. The instruction bits repeat every
four polls. All three data bits return with them after sixteen polls.

## The cells to watch

At `t = 12,288 k`, put `j = 6 + t` and denote the cell at `j+i` by
`x[i]`. Here are the data sites and the two-tick writes.

```text
               j    j+1     j+2   j+3   j+4
t             high  sign    low    A     B
t+1                               low′
t+2                        high′
```

The command is `A OR B`. The raw sign at `j+1` gives the direction on
**every update**. Thus the five input sites suffice to see the complete
arithmetic. Both written cells are precisely the corresponding
counter inputs at the next poll. On a hold, the direction is dormant
and its representation may change. A fixed local reading works at
all polls, including those holds.

```text
direction = x[1] XOR ((x[5] XOR x[7]) AND x[9])
                 XOR ((NOT x[3]) AND x[6] AND x[2])
```

A program bit uses a finite header chosen from the table in
[`spindle_axle_dial_meter_turn_quart.py`](spindle_axle_dial_meter_turn_quart.py).
The CLI writes bits in execution order. Lean numbers the first
instruction as the least significant bit.

## What a single changed cell does

The diagnostics flip one cell of the evolved row immediately after
sampling a poll. All later polls are taken from that same changed run.

* Changing offset 1 reverses the sign without changing the input
  value. On an update this changes the result by two modulo four.
* In a constant script, changing offset 4 switches `0000` and `1111`
  indefinitely with all three data bits preserved.
* With upcoming instructions `0100`, changing offset 5 leaves the
  current hold and its counter write unchanged. The new script is
  `0001`, placing the update two polls later. This intervention also
  changes the dormant logical direction.

These tests establish causality. The ordinary program progresses by
its own cyclic rotation. A separate computation that intentionally
issues the diagnostic program changes remains to be built.

## Reproduce the runs

With `orbit_fast` built, run from the repository root.

```sh
python -m research.track.spool.spindle_axle_dial_meter_turn_quart 1101 1 0 --last 16
python -m research.track.spool.spindle_axle_dial_meter_turn_quart 0000 3 0 --flip command --at 3
python -m research.track.spool.spindle_axle_dial_meter_turn_quart 0100 2 0 --flip delay
python -m unittest discover -s tests/python/track -p 'test_track_spool_spindle_axle_dial_meter_turn_quart.py'
```

The fast runner checks all 128 initial states against the entire
195-site next header and one more period of the eastern stock. A
separate test regenerates the packed Lean witness.

## What is proved

The module prefix is `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuart`.

* `Clock`, `Bits` and `Step` use 128 parallel lanes in the Lean kernel.
  Each lane is one script and data state. Sixteen consecutive checks
  of 768 ordinary ticks establish the full 12,288-tick transition.
* `Board` proves that the exterior is fixed. `Run` and `Write` identify
  every command, sign, data bit and subsequent physical write.
  `Return` proves the complete half-line recurrence.
* `Edit` and `Branch` prove the three interventions above, including
  all later polls. `Register` proves all four-bit scripts, independent
  literal data cells and the sixteen-poll bound.

This is a 128-state family, including its programs. The full moving
code repeats after at most 196,608 ticks. Longer computation needs
an additional supply of changing state outside these 195 sites.
The source-driven terminal update of Tempo and the perpetual
program of Quart are separate results. Neither supplies an
unbounded cyclic-tag halt detector.
