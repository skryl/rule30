# A three-cell alarm at an unknown record

Watch sites **0, 1, 2** at every tick of ordinary Rule 30. The alarm is
`000`. For the six-rule cyclic tag inputs below with one selector,
the alarm occurs iff the queue empties. The number of preceding
commands, the tape length and the selected record are absent from
the detector. The same detector also works after any number of earlier
positive reports, identifying each terminal write in a longer stream.

The input contains a selector. This is a restricted family where the
selected data bit determines halting. The physical row processes
the records in order. It does not implement a general queue, and the
physical time of a report need not match its tag command number.

## One source, two independent bits per record

An input record is `a b !a 1 0 0`. Both the data bit a and the selector
b can be chosen independently in every record. The fixed cyclic
appendants in order are

```
0     000010     0     00000     000010     000000
```

The initial sweep emits six zeros for each unselected record.
For a selected record it emits one of the following twelve-bit words.

| a | Written in the first sweep | Phase of the generated high | Written by this high |
| --- | --- | ---: | --- |
| 0 | 000010 000000 | 4 | 000010 |
| 1 | 000001 000000 | 5 | 000000 |

The phases come from the placement of the high. If a is one, the
first zero precedes the six-bit appendant of b. Otherwise it follows
that appendant. All output lengths preserve six-bit alignment.
The third sweep removes each blank block and regenerates each live
block. The survivors now repeat forever.

With a single selector, let n be the number of earlier records and
N the total number. The generated high appears at zero-based command
**6N + 6n + 4 + a**. The alarm occurs exactly at **500n + 496**
when a is one and never when it is zero. Additional suffix records
can change the command number without changing the alarm time.

With several selectors the same test detects **each terminal write**.
The source halts iff all selected writes are terminal. Thus for a
mixture of live and terminal writes, the source survives even though
the terminal writes are visible. With no selectors the queue drains
without an alarm.

## Physical construction

The initial row has a fixed `10` period extending westward and a
blank eastern tail. Its finite patch starts at 1−2000N and ends at
site 2. The two easternmost cells read `01`. Everything from site 3
on may be changed arbitrarily. No changes occur during normal use.

To compile a record, set the western control column at site 0 high
except for five low pairs at the following offsets from 500n. Each
pair has its second low eight ticks after the first.

```
410     428+a     449     467+3b     488
```

Only the two independent bit positions vary. In particular, no
control position encodes their conjunction. Use the inverse western
column construction of [Pulse Gap](../pulse_gap/README.md)
to compute the finite patch. The stream ends in permanent highs,
forcing alternating western material at the end. A predecessor of
`010` forces a high immediately to the west, so each reverse step
loses at most four cells of this texture. This proves the uniform
2,000-cell bound per record.

Before each operation at least 405 consecutive high ticks force a
90-cell alternating aperture. The first operand is visible at site
0 on tick 428, generated at site 3 on tick 451, and copied to site 2
on tick 452. The second operand reaches site 0 at tick 467. In each
case add 500n. The result controls whether the marker starting at
488 has a companion eight ticks later. Only a high result suppresses
the companion. At this instant the three raw cells are zero.

Independently replace any subset of the generated site-3 bits on
their respective ticks 451. For every record, if c is its replacement
or its untouched a, then an alarm occurs iff **c AND b**. No other
alarms are possible. The reset works for arbitrary earlier changes
of this form. The proof covers finite or infinite streams of operations,
with periodic exterior guaranteed here for finite inputs.

A second detector needs only site 2. At start s read offsets
0, 8, 9, 10, 16. The five samples are `01100` exactly when the
three-cell alarm fires at s+16. Both detectors slide by one tick.

## Proof and replay

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot`.

* [Plan](../../../Rule30/DoubleRelayBobbinTrackPulseSlotPlan.lean),
  [Reset](../../../Rule30/DoubleRelayBobbinTrackPulseSlotReset.lean),
  [Edit](../../../Rule30/DoubleRelayBobbinTrackPulseSlotEdit.lean),
  [Field](../../../Rule30/DoubleRelayBobbinTrackPulseSlotField.lean) and
  [Gate](../../../Rule30/DoubleRelayBobbinTrackPulseSlotGate.lean) certify
  the aperture and the two-operand calculation.
* [Read](../../../Rule30/DoubleRelayBobbinTrackPulseSlotRead.lean) and
  [Alarm](../../../Rule30/DoubleRelayBobbinTrackPulseSlotAlarm.lean)
  prove `alarms`, `fired`, `raw` and `same` on every tick.
* [Tail](../../../Rule30/DoubleRelayBobbinTrackPulseSlotTail.lean),
  [Build](../../../Rule30/DoubleRelayBobbinTrackPulseSlotBuild.lean) and
  [Encoding](../../../Rule30/DoubleRelayBobbinTrackPulseSlotEncoding.lean)
  provide the periodic materials and checked packed compiler.
* [Program](../../../Rule30/DoubleRelayBobbinTrackPulseSlotProgram.lean),
  [Halt](../../../Rule30/DoubleRelayBobbinTrackPulseSlotHalt.lean),
  [Command](../../../Rule30/DoubleRelayBobbinTrackPulseSlotCommand.lean),
  [Source](../../../Rule30/DoubleRelayBobbinTrackPulseSlotSource.lean) and
  [Slot](../../../Rule30/DoubleRelayBobbinTrackPulseSlot.lean) establish
  `Source.command`, `Source.reports`, `Source.edits`,
  `Source.allTicks`, `Source.correct` and `Source.late`.

```sh
python3 -m research double_relay_bobbin_track_pulse_slot 00110110 00000100
python3 -m research double_relay_bobbin_track_pulse_slot 00110110 00000100 --edit 5 0
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_pulse_slot.py
lake build Rule30.DoubleRelayBobbinTrackPulseSlot
```

The first example emits the terminal write at command 83. The physical
alarm occurs at tick 2,996. Replacing only site 3 at tick 2,951 by
zero suppresses it, with every earlier tick unchanged.
