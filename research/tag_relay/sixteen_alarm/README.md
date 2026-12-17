# Reading sixteen Holly Four packets at the launch site

The [sixteen fixed launches](../sixteen/README.md) now have a single
stationary detector shared by all sixteen inputs. The detector looks at
sites −16 through 0 in their original physical coordinates. Each launch
gives **exactly one match over all time**, at a different tick. A second
reader examines only site 0, for seventeen consecutive ticks. Its only
match begins at exactly the same tick.

| Reading | Pattern in increasing site or time order |
| --- | --- |
| Sites −16 through 0 at tick t | `00011100101011000` |
| Site 0 at ticks t through t+16 | `01111111110000000` |

The tick t is 2564 − 101k, where k is the packet's
[delay](../sixteen/README.md#read-the-result). The range is 645 to
2564. Dropping the site at −16 or dropping the final temporal reading
introduces a false positive for packet 0 at tick 286. This proves
sharpness for these two anchored signatures. It leaves open shorter
detectors of a different form.

## Robustness to unknown eastern data

Leave the initial row unchanged through site 816 and allow anything
farther east. The future of site 0 starting at its advertised tick is
still exactly known. At offsets u ≥ 0 the answer equals stock phase
93+10u except at the seven offsets 0, 2, 4, 5, 11, 13 and 15, where
the bit is inverted. Two consequences hold even with this arbitrary
eastern material.

* Among the sixteen candidate dates, the last low at site 0 is the
  correct date. This decodes the packet with sixteen fixed readings.
* A set of 29 readings, all at site 0, accepts precisely the advertised
  starting tick among **all** ticks. At offset 0 require low. At offsets
  101k for k from 1 through 25 require high. At offsets 2582, 2591 and
  2642 require the stock value at phase 93+10u. Those three samples
  uniquely identify the clock residue modulo 101. Earlier candidates
  on that residue encounter the real low at a required high. All later
  candidates on that residue start high.

The compact signatures above use the fixed 175-site board with a
blank eastern exterior. Arbitrary eastern data may change the earlier
readings. The construction recognizes arrival time. A physical return
that restores a reusable four-bit packet is a separate problem.

## Verification

* [Wave](../../../Rule30/TagRelaySixteenWave.lean) proves the future waveform
  at a crossing using the ten-tick eastbound advance and finite checks
  of all remaining high bits in short cones.
* [Column](../../../Rule30/TagRelaySixteenColumn.lean) proves `Trigger.label`
  and `Trigger.sparse` for arbitrary eastern material.
* [Scan](../../../Rule30/TagRelaySixteenScan.lean) checks the finite prehistory
  in Lean's kernel through 99 ticks after each crossing.
* [Alarm](../../../Rule30/TagRelaySixteenAlarm.lean) proves `pulse`, `temporal`
  and `sharp`. After the finite check, stock exclusion handles all
  later times.
* [Replay](tag_relay_sixteen_alarm.py) samples the original Rule 30
  light cones, including a test with a changed eastern tail.

```sh
lake build Rule30.TagRelaySixteenAlarm Rule30.TagRelaySixteenColumn
python -m research tag_relay_sixteen_alarm
python -m unittest discover -s tests -p test_tag_relay_sixteen_alarm.py
```
